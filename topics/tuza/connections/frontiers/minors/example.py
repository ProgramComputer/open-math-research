"""The two dense sides can have incompatible triangle-rainbow edge colorings."""
from itertools import combinations, permutations, product

def edge(u, v):
    return tuple(sorted((u,v)))

def copies(E, m):
    def expand(i):
        return [i] if i < 4 else [i + 9*j for j in range(m)]
    return {edge(a,b) for u,v in E for a in expand(u) for b in expand(v)}

def triangles(E):
    vertices = sorted(set().union(*E))
    for vs in combinations(vertices, 3):
        t = tuple(combinations(vs,2))
        if all(e in E for e in t):
            yield t

def traces(E):
    ts = list(triangles(E))
    def recurse(colors):
        if all(len(set(t)&colors.keys())==3 for t in ts):
            yield tuple(colors[e] for e in rim)
            return
        t = max((t for t in ts if len(set(t)&colors.keys())<3),
                key=lambda t:len(set(t)&colors.keys()))
        for perm in permutations(range(3)):
            if all(colors.get(e,c)==c for e,c in zip(t,perm)):
                yield from recurse(colors|dict(zip(t,perm)))
    return set(recurse({}))

rim = [edge(i,(i+1)%4) for i in range(4)]
left = set(rim)|set(product(range(4),(4,5)))|{(4,5)}
right = set(rim)|{(0,6),(1,6),(1,7),(6,7),(2,7)}|{(i,8) for i in (0,1,2,3,6,7)}
colors_l = [0,1,0,1,2,3]
colors_r = [0,1,2,1,None,None,2,0,3]
assert all(colors_l[u]!=colors_l[v] for u,v in left)
assert all(colors_r[u]!=colors_r[v] for u,v in right)
l, r = traces(left), traces(right)
assert l and r and not l&r
assert all(len(set(c))==1 for c in l) and all(c[0]!=c[1] for c in r)
print('rim traces left, right, common:',len(l),len(r),len(l&r))
for m in (1,2,5,11):
    E = copies(left|right,m)
    degree = min(sum(x in e for e in E) for x in set().union(*E))
    assert degree>=m
    print('multiplicity, edges, minimum degree:',m,len(E),degree)
print('PASS')
