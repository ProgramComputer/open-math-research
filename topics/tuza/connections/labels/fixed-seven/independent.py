"""Independent full-graph check. A packing is a clique of compatible triangles."""
from collections import Counter
from itertools import combinations,product
def E(t): return frozenset(combinations(sorted(t),2))
def clique_bound(graph,order,known):
    # Prove that no clique larger than 'known' exists by coloring the candidates.
    n=len(order)
    adjacent=[sum(1<<j for j in range(n) if graph[i].isdisjoint(graph[j])) for i in order]
    nodes=0
    def search(S,need):
        nonlocal nodes
        nodes+=1
        if need==0:raise ValueError("larger packing")
        colors=0
        seq=[]
        remain=S
        while remain:
            W=remain
            colors+=1
            while W:
                bit=W&-W
                i=bit.bit_length()-1
                remain^=bit
                W&=~(bit|adjacent[i])
                seq.append((i,colors))
        for i,c in reversed(seq):
            if c<need:return
            search(S&adjacent[i],need-1)
            S^=1<<i
    search((1<<n)-1,known+1)
    return nodes

owners=['018','029','034','125','136','247','567']
tips='abcdefg'
# Equal labels occur only within these five groups. Give every other spoke a fresh label.
groups=['8a9b4c5d','3c2d','0c7f','1d4f','3e7g']
spokes={v+t for o,t in zip(owners,tips) for v in o}
tags={}
for i,g in enumerate(groups):
 for j in range(0,len(g),2):tags[g[j:j+2]]=i
for x in sorted(spokes-tags.keys()):tags[x]=max(tags.values())+1
assert set(tags)==spokes
blocks=[o+t for o,t in zip(owners,tips)]
units={x:x+chr(65+i)+chr(80+i) for x,i in tags.items()}
V=sorted(set(''.join(blocks+list(units.values()))))
G=set().union(*(E(t) for t in blocks+list(units.values())))
P=owners+[u[:3] for u in units.values()]
A=set().union(*(E(t) for t in P))
assert len(A)==3*len(P)==84 and A<=G
tri=[t for t in combinations(V,3) if E(t)<=G]
assert len(tri)==117 and len(V)==45 and len(G)==140
K4={frozenset(t) for t in combinations(V,4) if E(t)<=G and len(E(t)&A)==3 and any(set(p)<=set(t) for p in P)}
assert K4==set(map(frozenset,units.values()))
assert not any(E(t)<=G for t in combinations(V,5))
H=set().union(*map(E,owners))
assert all(tuple(x) in G-H for x in tags)
assert all(len(E(t)&H)!=2 for t in tri)
others=[t for t in tri if E(t)<=H and ''.join(t) not in owners]
print('Graph',len(V),len(G),len(tri),'units',len(K4))
print('Non-owner demands',list(map(''.join,others)))
# Give earlier colors first to the unit faces. Every triangle is retained.
clusters=list(units.values())+blocks
tri.sort(key=lambda t:next((i for i,z in enumerate(clusters) if set(t)<=set(z)),28))
print('Packing upper bound 28, explored nodes',clique_bound([E(t) for t in tri],range(len(tri)),28))
def remaining(p):
    bought={tuple(x for x in o if x!=v) for o,v in zip(owners,p)}
    return [t for t in others if not E(t)&bought]
live=remaining('0005125')
assert len(live)==4 and len(set().union(*map(E,live)))==12
print('Four edge-disjoint demands',list(map(''.join,live)))
p='0035647'
assert not remaining(p)
cover={tuple(x for x in o if x!=v) for o,v in zip(owners,p)}
# A spoke and the edge opposite it cover their four-clique.
cover.update(tuple(x) for x in units)
cover.update(tuple(u[2:]) for u in units.values())
assert len(cover)==42 and all(E(t)&cover for t in tri)
print('Alternative cost b=0. Cover size',len(cover))
print('PASS')
