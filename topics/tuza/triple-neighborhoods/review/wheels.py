"""Transport the literal pentagonal certificates through all labelled page placements."""
from collections import Counter
from itertools import combinations, product
import argparse
import json
from pathlib import Path


def edge(x, y):
    return (x, y) if x < y else (y, x)


def graph(pages):
    rims = list(range(1,6))
    base = {edge(0,x) for x in rims}
    for j,x in enumerate(rims):
        y=rims[(j+1)%5]
        base.add(edge(x,y))
        if pages[j] is not None:
            base.update((edge(x,pages[j]),edge(y,pages[j])))
    present={v for e in base for v in e}
    base.update((x,b) for b in (20,21,22) for x in present)
    adj={}
    for x,y in base:
        adj.setdefault(x,set()).add(y);adj.setdefault(y,set()).add(x)
    return base,{e:adj[e[0]] & adj[e[1]] for e in base}


def reductions(cert,mapping,edges,third):
    selected={edge(mapping[a],mapping[b]) for a,b in cert['cover']}
    assert selected<=edges and len(selected)==len(cert['cover'])
    spent=set()
    for original in cert['packing']:
        t=[mapping[x] for x in original]
        assert len(t)==len(set(t))==3
        es={edge(x,y) for x,y in combinations(t,2)}
        assert es<=edges and not es & spent
        spent.update(es)
    assert len(selected)<=2*len(cert['packing'])
    marks=spent-selected;assert marks
    for x,y in marks:
        assert len(third[x,y])==5
        for z in third[x,y]:
            assert selected.intersection((edge(x,y),edge(x,z),edge(y,z)))
    return len(cert['packing']),len(selected),len(marks)


def audit(file):
    certificates=json.loads(file.read_text())
    assert set(certificates)=={'distinct_adjacent','constant_three'}
    known={};counts=Counter();tests=Counter()
    for pages in product((None,6,7,8,9,10),repeat=5):
        graph_edges,third=graph(pages)
        if max(map(len,third.values()))>5:
            counts['book_violation']+=1;continue
        applicable=False
        for start in range(5):
            for step in (1,-1):
                # Image of the original cyclic order 1,2,3,4,5.
                order=[(start+i*step)%5 for i in range(5)]
                es=[pages[(j-(step<0))%5] for j in order]
                mapping={0:0,20:20,21:21,22:22,**{i+1:x+1 for i,x in enumerate(order)}}
                if es[3] is not None and es[4] is not None and es[3]!=es[4]:
                    kind='distinct_adjacent';mapping.update({6:es[3],7:es[4]})
                elif es[2] is not None and es[2]==es[3]==es[4]:
                    kind='constant_three';mapping[6]=es[2]
                else:continue
                values=reductions(certificates[kind],mapping,graph_edges,third)
                assert known.setdefault(kind,values)==values
                applicable=True;tests[kind]+=1
        if sum(x is not None for x in pages)>=4:assert applicable
        counts['certified' if applicable else 'below_hypothesis']+=1
    return dict(placements=dict(counts),transported_certificates=dict(tests),witnesses=known)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('file',type=Path);p.add_argument('--record',type=Path)
    args=p.parse_args()
    if not __debug__:p.error('enable Python assertions')
    r=audit(args.file);print(json.dumps(r,sort_keys=True))
    if args.record:args.record.write_text(json.dumps(r,indent=2)+'\n')
