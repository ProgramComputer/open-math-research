"""Independently verify the 1,488 direct ambient graph certificates."""
from collections import Counter
import json
from pathlib import Path
import sys
sys.dont_write_bytecode=True
from house_geometry import graph,neighbors,boundary


def check(bundle, remaining):
    pairs=json.loads((bundle/'pairs.json').read_text())
    seen=set();totals=Counter();offstar=0
    for line in (bundle/'certificates.jsonl').open():
        c=json.loads(line);i=c['id'];assert 0<=i<len(pairs) and i not in seen;seen.add(i)
        known=graph(pairs[i]);cov={tuple(e) for e in c['cover']};mark={tuple(e) for e in c['mark']}
        assert mark and mark|cov<=known and len(cov)<=2*len(c['packing'])
        spent=set()
        for t in c['packing']:
            assert len(t)==len(set(t))==3
            tri=boundary(t);assert tri<=known and tri.isdisjoint(spent);spent.update(tri)
        assert spent<=cov|mark
        for a,b in mark:
            common=neighbors(known,a)&neighbors(known,b)
            if a>1:
                assert len(common)==5;offstar+=1
            assert all(cov&boundary((a,b,u)) for u in common)
        totals[c['family']]+=1
    left=set(range(len(pairs)))-seen
    assert len(pairs)==1587 and len(left)==99 and left==set(remaining)
    return dict(positive=len(seen),offstar_mark_uses=offstar,families=dict(totals))

if __name__=='__main__':
    bundle=Path(sys.argv[1]);remaining=json.loads(Path(sys.argv[2]).read_text());print(json.dumps(check(bundle,remaining)))
