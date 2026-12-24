"""Python 3.10+, no dependencies. Exact census of one proposed local obstruction."""
from itertools import combinations

parts = [[0,1],[2,3],[4,5],[6,7],[8]]
edges = [tuple(sorted((u,v))) for i,part in enumerate(parts) for u in part
         for v in parts[(i+1)%5] if (u,v) not in {(3,4),(3,5)}]
assert len(edges)==len(set(edges))==14
assert min(sum(i in e for e in edges) for i in range(9))>=2
assert not any(set(combinations(t,2)) <= set(edges) for t in combinations(range(9),3))
full = (1 << len(edges)) - 1
covers = [9]*(full+1)
for vertices in range(1 << 9):
    hit=sum(1<<i for i,(u,v) in enumerate(edges) if vertices & ((1<<u)|(1<<v)))
    covers[hit]=min(covers[hit],vertices.bit_count())
# Propagate minima to submasks, one optional edge at a time.
for i in range(len(edges)):
    for x in range(full+1):
        if x & (1<<i): covers[x^(1<<i)]=min(covers[x],covers[x^(1<<i)])
matchings=[(0,0)]
for i,(u,v) in enumerate(edges):
    vertices=(1<<u)|(1<<v)
    matchings += [(x | 1<<i,used | vertices) for x,used in matchings if not used & vertices]
matchings=[x for x,_ in matchings]
assert max(x.bit_count() for x in matchings)==4
assert min(covers[full^x] for x in matchings)==covers[full]==5
exceptional=[]
for graph in range(full+1):
    if all(covers[graph^m]>m.bit_count() for m in matchings if m & graph == m):
        exceptional.append(graph)
assert exceptional==[full]
print(len(edges),'edges,',len(matchings),'matchings,',full,'proper subgraphs all pass,')
print('full graph alone fails, maximum matching 4, minimum residual cover 5.')
