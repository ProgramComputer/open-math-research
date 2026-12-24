"""Exhaust the intersection systems of up to five labeled, edge-disjoint triangles."""
from itertools import combinations, product
from collections import Counter
from functools import lru_cache

@lru_cache(None)
def cover(T):
    if not T: return 0
    return 1+min(cover(tuple(B for B in T if e not in B)) for e in T[0])

def enumerate_linear(r):
    candidates=[s for k in range(r,1,-1) for s in combinations(range(r),k)]
    def extend(start,blocks,counts,pairs):
        yield blocks
        for h in range(start,len(candidates)):
            B=candidates[h]
            if any(counts[i]>=3 for i in B): continue
            D=frozenset(combinations(B,2))
            if not pairs.isdisjoint(D):continue
            yield from extend(h+1,blocks+[B],[t+(i in B) for i,t in enumerate(counts)],pairs|D)
    yield from extend(0,[],[0]*r,set())

def example(r):
    systems=0
    stats=Counter()
    fails=Counter()
    stored={}
    for blocks in enumerate_linear(r):
        systems+=1
        owners=[[j for j,B in enumerate(blocks) if i in B] for i in range(r)]
        nv=len(blocks)
        for o in owners:
            while len(o)<3:o.append(nv);nv+=1
        auto={e:i for i,o in enumerate(owners) for e in combinations(o,2)}
        assert len(auto)==3*r
        demands=[]
        for u in combinations(range(len(blocks)),3):
            D=tuple(combinations(u,2))
            if all(e in auto for e in D) and len({auto[e] for e in D})==3:
                demands.append(D)
        maximum=0
        for centers in product(*owners):
            alive=tuple(T for T in demands if all(centers[auto[e]] in e for e in T))
            b=cover(alive)
            maximum=max(maximum,b)
            stats[b]+=1
            if b<=r//2:continue
            key=tuple(sorted(map(len,blocks)))
            fails[key]+=1
            stored.setdefault(key,(owners,centers,alive))
    print('r',r,'systems',systems,'choices',sum(stats.values()),'b distribution',sorted(stats.items()))
    for key in sorted(fails):
        print('above floor',key,fails[key],stored[key])
    assert sum(stats.values())==systems*3**r
if __name__=='__main__':
    for r in range(1,6):example(r)
