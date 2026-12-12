"""Reconstruct the total graph and minimize purchases by enumerating root spoke sets."""
from collections import Counter
from itertools import combinations

roots = tuple(range(9))
link = set(combinations(range(4), 2)) | set(combinations(range(4, 8), 2))
link |= {(2,6), (0,8), (1,8), (4,8), (5,8)}
rims = sorted(link)
root = 9
edges = set(rims) | {(v,root) for v in roots}
for j,(a,b) in enumerate(rims,10):
    edges.update({(a,j),(b,j)})
for (i,e),(j,f) in combinations(enumerate(rims,10),2):
    if set(e)&set(f): edges.add((i,j))
edges = sorted(edges)
vertices = set.union(*(set(e) for e in edges))
E = {e:1<<j for j,e in enumerate(edges)}
tri = {t:sum(E[e] for e in combinations(t,2)) for t in combinations(sorted(vertices),3)
       if all(e in E for e in combinations(t,2))}
local = [(t,mask) for t,mask in tri.items() if max(t)<=root]
spokes = sum(E[v,root] for v in roots)
possible = [sum(E[v,root] for v in roots if m>>v&1) for m in range(512)]
rim_triangles = [(E[e],E[e[0],root]|E[e[1],root]) for e in rims]
frequency = Counter()
def visit(j, used, count):
    if count:
        forced = used & ~spokes
        # Each forced rim has its own exterior witness triangle disjoint from all
        # other such witnesses. Off-rim witness edges cannot meet a centered triangle.
        obligations = [(rim, radial) for rim,radial in rim_triangles
                       if not rim & forced and radial & used]
        best = len(edges)
        certificate = None
        for q in possible:
            if (q|forced).bit_count() >= best: continue
            cover = q | forced
            for rim,radial in obligations:
                if not q & radial: cover |= rim
            if cover.bit_count() < best:
                certificate = cover
                best = cover.bit_count()
        assert all(mask & certificate for mask in tri.values() if mask & used)
        frequency[best-2*count] += 1
    for i in range(j,len(local)):
        mask = local[i][1]
        if not used & mask:
            visit(i+1,used|mask,count+1)
visit(0,0,0)
assert frequency == {1:384, 2:1849, 3:2070, 4:601, 5:48}
print(len(vertices),len(edges),len(local),sorted(frequency.items()))
