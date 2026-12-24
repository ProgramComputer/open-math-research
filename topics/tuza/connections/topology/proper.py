"""Independent check for the proper-subgraph premise of the topology argument."""
from collections import Counter
from itertools import combinations
V=frozenset(range(13))
E={frozenset((v,(v+d)%13)) for d in (1,5) for v in V}
assert len(E)==26 and all(any(frozenset(e) not in E for e in combinations(t,2)) for t in combinations(V,3))
def matchings(edges):
    if not edges:
        yield set()
        return
    e,*rem=edges
    yield from matchings(rem)
    for m in matchings([f for f in rem if not e&f]):
        yield m | {e}
stats=Counter()
for n in range(4,14):
    for vertices in combinations(V,n):
        edges={e for e in E if e.issubset(vertices)}
        degrees={v:sum(v in e for e in edges) for v in vertices}
        if min(degrees.values())<3:continue
        stats['induced',n]+=1
        possible=[e for e in edges if all(degrees[v]==4 for v in e)]
        # For each edge-critical graph with independence number a, every
        # edge is uniquely induced on some (a+1)-set. Test all at once.
        induced=[[(frozenset(c),{e for e in edges if e.issubset(c)}) for c in combinations(vertices,k)] for k in range(n+1)]
        for missing in matchings(possible):
            graph=edges-missing
            stats['all',n]+=1
            for k in range(n+1):
                if not any(inside<=missing for _,inside in induced[k]):break
            a=k-1
            if (n-a)%2==0:continue
            stats['odd cover',n]+=1
            unique=set()
            for _,inside in induced[k]:
                hits=inside-missing
                if len(hits)==1: unique.update(hits)
            if unique==graph:
                stats['odd critical',n]+=1
                assert graph==E and n-a==9
print(sorted(stats.items()))
print('total candidate graphs',sum(v for (t,n),v in stats.items() if t=='all'))
assert stats['odd critical',13]==1
