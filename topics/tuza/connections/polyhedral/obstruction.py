"""Pure Python check for a nine-vertex obstruction to weakened exchange claims."""
from itertools import combinations
from functools import lru_cache

def triangles(edges):
    return tuple(frozenset((a+b,a+c,b+c)) for a,b,c in combinations('012345678',3) if {a+b,a+c,b+c}<=edges)

@lru_cache(None)
def nu(ts):
    if not ts:
        return 0
    t=ts[0]
    return max(nu(ts[1:]), 1+nu(tuple(s for s in ts[1:] if not s&t)))

@lru_cache(None)
def tau(ts):
    if not ts:
        return 0
    return 1+min(tau(tuple(s for s in ts if e not in s)) for e in ts[0])

def check(edges,k):
    ts=triangles(edges)
    print('edges',len(edges),'triangles',len(ts),'nu',nu(ts),'tau',tau(ts))
    assert nu(ts)==k
    assert tau(ts)==7
    assert all(nu(triangles(edges-{e}))==k for e in edges)
    assert all(1+nu(triangles(edges-t))==k for t in ts)

H=set('03 14 24 05 15 45 06 26 36 07 17 27 37 47 57 67 08 18 28 38 48 58 68'.split())
assert '13' not in H
edge=lambda a,b: ''.join(sorted((a,b)))
assert {x for x in '012345678' if {edge('1',x),edge('3',x)}<=H}=={'7','8'}
check(H,6)
for x in '78':
    check(H-{'1'+x,'3'+x},5)
G=H|{'13'}
print('restored',nu(triangles(G)),tau(triangles(G)))
assert (nu(triangles(G)),tau(triangles(G)))==(6,8)
