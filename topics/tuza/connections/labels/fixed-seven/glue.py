"""Verify the shared-edge example on two copies starting from independent.py."""
import independent as a
from itertools import combinations
from collections import defaultdict

def check(n):
    common=set(a.units['0a'][2:])
    assert len(common)==2 and a.E(common).isdisjoint(a.A)
    def rename(i,x):return (0 if x in common else i,x)
    def copy(i,S):return tuple(sorted(rename(i,x) for x in S))
    G={copy(i,e) for i in range(n) for e in a.G}
    V=set().union(*G)
    tri=[t for t in combinations(sorted(V),3) if a.E(t)<=G]
    assert len(tri)==117*n
    assert all(len({i for i,x in t if x not in common})==1 for t in tri)
    P=[copy(i,p) for i in range(n) for p in a.P]
    assert len(set().union(*map(a.E,P)))==84*n
    H={copy(i,e) for i in range(n) for e in a.H}
    K={copy(i,[x for x in o if x!=v]) for i in range(n) for o,v in zip(a.owners,'0005125')}
    live=[t for t in tri if a.E(t)<=H and not a.E(t)&K]
    assert len(live)==4*n and len(set().union(*map(a.E,live)))==12*n
    # A single triangle component, every edge on a triangle.
    reached={tri[0]}
    while True:
        seen=set().union(*map(a.E,reached))
        more={t for t in tri if a.E(t)&seen}
        if more==reached:break
        reached=more
    assert len(reached)==len(tri) and seen==G
    for deleted in V:
        adj=defaultdict(set)
        for x,y in G:
            if deleted not in (x,y):adj[x].add(y);adj[y].add(x)
        stack=[next(iter(V-{deleted}))]
        R=set()
        while stack:
            x=stack.pop()
            if x not in R:
                R.add(x);stack.extend(adj[x]-R)
        assert R==V-{deleted}
    print('copies',n,'vertices',len(V),'edges',len(G),'triangles',len(tri),'packing',len(P),'r',7*n,'b',len(live))
for n in (1,2,3):check(n)
print('PASS')
