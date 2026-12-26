"""A 2+2 label defeats extension of the displayed per-label estimate."""
from itertools import combinations
from functools import cache


def edges(vertices):
    return frozenset(''.join(e) for e in combinations(sorted(vertices), 2))


units = ['xtpq', 'yspq']
blocks = ['xabt', 'xcdt', 'yaes', 'ycfs']
packed = ['xtp', 'ysp'] + [b[:3] for b in blocks]
graph = frozenset.union(*(edges(c) for c in units+blocks+['be', 'df']))
vertices = sorted(set(''.join(graph)))
faces = {''.join(T): edges(T) for T in combinations(vertices,3) if edges(T) <= graph}
packed_edges = frozenset.union(*(edges(t) for t in packed))
assert len(packed_edges) == 3*len(packed)
U = []
for n in [4,5]:
    for c in combinations(vertices,n):
        if edges(c) <= graph and len(packed_edges & edges(c)) == 3*(n-3) and sum(edges(t)<=edges(c) for t in packed)==n-3:
            U.append(''.join(c))
assert sorted(U) == sorted(''.join(sorted(c)) for c in units)
exceptional = set(packed[2:])
residual = graph - frozenset.union(*(edges(t) for t in exceptional))
for block in blocks:
    t, tip = block[:3],block[3]
    for u,v in combinations(t,2):
        assert [w for w in vertices if w not in t and edges(u+w) | edges(v+w) <= residual] == [tip]
demands = [x for x,F in faces.items() if sum(bool(F & edges(t)) for t in exceptional)>1]
assert demands == ['abe', 'cdf']
print('units',U, 'packed',packed, 'demands',demands)
print('triangle count',len(faces))


@cache
def nu(active):
    if not active:
        return 0
    t = min(active)
    return max(nu(active-{t}), 1+nu(frozenset(s for s in active if not (faces[s]&faces[t]))))


@cache
def tau(active):
    if not active:
        return 0
    return 1 + min(tau(frozenset(s for s in active if e not in faces[s])) for e in faces[min(active)])


print('packing',nu(frozenset(faces)), 'cover',tau(frozenset(faces)))
assert nu(frozenset(faces)) == len(packed)
for counts in [(1,1,0),(2,0,0)]:
    gains = [2*(t<2)+max(0,t-1) for t in counts]
    print('matches',counts, 'savings',sum(gains), 'required',3*4-2*2)
