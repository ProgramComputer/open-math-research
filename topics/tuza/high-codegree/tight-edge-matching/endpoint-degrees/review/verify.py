"""Verify the lower-endpoint catalogue and every certificate for its 1,086 pairs."""
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import gzip
import json
import subprocess
import sys
sys.dont_write_bytecode = True
from chamber import Chamber, edges, fixed_graph, literal, neighbors


def select(live):
    rows = {}
    counts = Counter()
    for i,pair in enumerate(live):
        # The five raw slots are occupied precisely by contacts or private edges.
        active=[]
        for private,*tips in pair:
            flags = set()
            for j,(a,b) in enumerate(sorted(edges(range(5)))):
                if private >> j & 1:
                    flags.update((a,b))
            flags.update(j for mask in tips for j in range(5) if mask>>j & 1)
            active.append(6+len(flags))
        if min(active)==11:
            continue
        graph=fixed_graph(pair)
        spokes = [e for e in graph if e[0] in (0,1) and e!=(0,1)]
        if any(len(edges(neighbors(graph,a)&neighbors(graph,b)) & graph)==6 for a,b in spokes):
            continue
        counts[min(active)]+=1
        rows[i]=[list(s) for s in pair]
    assert counts=={9:971,10:115} and len(live)==100119
    return rows


def verify(high, topic, work, cxx, prepared):
    matching = high/'tight-edge-matching'
    sys.path.insert(0,str(matching/'review'))
    import catalogue
    if prepared is None:
        sys.path.insert(0,str(high/'missing-fork'))
        from replay import compare_sites
        compare_sites(cxx,work,'k23',tuple(sorted(catalogue.MISSING)),
                      matching/'certificates/core-templates.txt.gz')
        prepared=work
    selected={}
    upstream,_ = catalogue.check(prepared/'sites.txt',prepared/'exceptions.txt',None,
                                 inspect_survivors=lambda live:selected.update(select(live)))
    assert upstream['ordered']==623858 and upstream['canonical']==110811
    bundle=topic/'certificates'
    seen=set()
    totals={}
    for kind in ('two-center','saturated'):
        census=Counter()
        for line in (bundle/f'{kind}.jsonl').read_text().splitlines():
            i,rows,pack,cover=json.loads(line)
            assert i not in seen and selected[i]==rows
            seen.add(i)
            graph=fixed_graph(rows)
            spent,x,marks=literal(graph,pack,cover)
            offstar=set()
            for a,b in marks:
                pages=neighbors(graph,a)&neighbors(graph,b)
                if a>1:
                    assert len(pages)==5
                    offstar.add((a,b))
                assert all(x & edges((a,b,w)) for w in pages)
            if kind=='two-center':
                assert not offstar
            census.update(rows=1,packing_triangles=len(pack),selections=len(x),
                          offstar_marks=len(offstar),using_offstar=bool(offstar))
        totals[kind]=dict(census)
    assert totals['two-center']['rows']==1038 and totals['saturated']['rows']==12
    pivots=json.loads((bundle/'pivots.json').read_text())
    assert len(pivots)==36
    source=high/'missing-path/review'
    sys.path.insert(0,str(source))
    from pivot_audit import check
    binary=work/'cover'
    subprocess.run([cxx,'-O3','-std=c++20',str(source/'coverage.cpp'),'-o',str(binary)],check=True)
    per_pivot={}; overall=Counter()
    with subprocess.Popen([str(binary)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as proc:
        for i,rows in pivots:
            assert i not in seen and rows==selected[i]
            seen.add(i)
            groups=[]
            with gzip.open(bundle/f'pivot-{i:04d}.jsonl.gz','rt') as stream:
                pivot=json.loads(next(stream))['pivot']
                for k in range(4):
                    n=int(next(stream))
                    assert n>0
                    records=(json.loads(next(stream)) for _ in range(n))
                    data,examples=check(Chamber(rows,pivot,k),records,proc)
                    assert not examples and data['uncovered']==0
                    data['witnesses']=n
                    overall.update(data)
                    groups.append(data)
                assert not stream.readline()
            per_pivot[i]=dict(vertex=pivot,groups=groups)
        proc.stdin.close()
        assert proc.wait()==0
    assert seen==selected.keys()
    return dict(domain=len(seen),direct=totals,pivot_totals=dict(overall),pivot=per_pivot)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--topic',type=Path,default=Path(__file__).resolve().parents[1])
    parser.add_argument('--prepared',type=Path,help='previously regenerated sites.txt and exceptions.txt')
    parser.add_argument('--cxx',default='c++')
    parser.add_argument('--save',type=Path)
    args=parser.parse_args()
    if not __debug__:parser.error('enable assertions')
    topic=args.topic.resolve()
    with TemporaryDirectory(prefix='tuza-endpoint-audit-') as tmp:
        report=verify(topic.parents[1],topic,Path(tmp),args.cxx,args.prepared)
    if args.save:args.save.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='pivot'},sort_keys=True))
