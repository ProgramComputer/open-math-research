"""Independent linear-path transfer, also stress-tested with an endpoint edge."""
from collections import Counter
from itertools import combinations, product
import json


def edge(a,b):
    return (a,b) if a<b else (b,a)


def shell(labels,closed):
    edges={(0,j) for j in range(1,6)} | {(a,a+1) for a in range(1,5)}
    if closed:edges.add((1,5))
    for start,w in enumerate(labels,1):
        if w is not None:edges.update((edge(start,w),edge(start+1,w)))
    vertices={s for e in edges for s in e}
    edges.update((s,b) for s in vertices for b in (20,21,22))
    neighbors={}
    for a,b in edges:
        neighbors.setdefault(a,set()).add(b)
        neighbors.setdefault(b,set()).add(a)
    return edges,{e:neighbors[e[0]]&neighbors[e[1]] for e in edges}


def check(certificate,mapping,graph,thirds):
    selected={edge(mapping[a],mapping[b]) for a,b in certificate['cover']}
    assert selected<=graph and len(selected)==len(certificate['cover'])
    spent=set()
    for row in certificate['packing']:
        triangle=[mapping[a] for a in row]
        assert len(triangle)==len(set(triangle))==3
        sides={edge(a,b) for a,b in combinations(triangle,2)}
        assert sides<=graph and sides.isdisjoint(spent)
        spent.update(sides)
    assert len(selected)<=2*len(certificate['packing'])
    marks=spent-selected;assert marks
    for a,b in marks:
        assert len(thirds[a,b])==5
        for c in thirds[a,b]:assert selected.intersection((edge(a,c),edge(b,c),(a,b)))
    return len(certificate['packing']),len(selected),len(marks)


def audit(path):
    certs=json.loads(path.read_text());assert set(certs)=={'end_distinct','middle_distinct','three_equal'}
    table={};tested=Counter();answers={}
    for closed in (False,True):
        stats=Counter();full=Counter()
        for labels in product((None,6,7,8,9),repeat=4):
            graph,pages=shell(labels,closed);fully_specified=None not in labels
            if max(map(len,pages.values()))>5:
                status='impossible'
            else:
                applied=False
                for flip in (False,True):
                    seq=labels[::-1] if flip else labels
                    mapping={0:0,20:20,21:21,22:22,**{v:(6-v if flip else v) for v in range(1,6)}}
                    choices=[]
                    for kind,l,r in [('end_distinct',seq[2],seq[3]),('middle_distinct',seq[1],seq[2])]:
                        if l is not None and r is not None and l!=r:choices.append((kind,{6:l,7:r}))
                    if seq[1] is not None and seq[1]==seq[2]==seq[3]:choices.append(('three_equal',{6:seq[1]}))
                    for kind,pmap in choices:
                        values=check(certs[kind],mapping|pmap,graph,pages)
                        assert answers.setdefault(kind,values)==values
                        tested[kind]+=1;applied=True
                if fully_specified:assert applied
                status='certified' if applied else 'below_hypothesis'
            stats[status]+=1
            if fully_specified:full[status]+=1
        table['with_endpoint_edge' if closed else 'without_endpoint_edge']=dict(all_placements=dict(stats),four_pages=dict(full))
    return dict(patterns=table,transported_certificates=dict(tested),witnesses=answers)
