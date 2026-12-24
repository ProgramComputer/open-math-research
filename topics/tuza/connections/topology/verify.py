"""Check the local costs for the overlap extension, with exact arithmetic."""
from functools import lru_cache
from itertools import combinations
from math import comb
import sys

E = tuple((i,j) for i,j in combinations(range(13),2) if (i-j)%13 in (1,5,8,12))
assert len(E) == 26
F = frozenset(E)
def affine(a,b):
    return {e:tuple(sorted((a*x+b)%13 for x in e)) for e in E}
autos = [affine(a,b) for a in [1,5,8,12] for b in range(13)]
assert all(set(m.values()) == F for m in autos)
normal = {e:next(m for m in autos if m[e]==(0,1)) for e in E}

@lru_cache(None)
def cover(K):
    if not K: return 0
    return 1 + min(cover(tuple(f for f in K if v not in f)) for v in K[0])

@lru_cache(None)
def eta(K):
    # At each cardinality, test exactness of the augmented F_2 chains.
    faces = [()]
    last = 0
    for size in range(8):
        if not faces: return 99  # acyclic
        bigger = [a+(j,) for a in faces
                  for j in range(a[-1]+1 if a else 0,len(K))
                  if all(set(K[j]).isdisjoint(K[x]) for x in a)]
        index = {a:i for i,a in enumerate(faces)}
        basis = {}
        for a in bigger:
            col = sum(1 << index[a[:j]+a[j+1:]] for j in range(len(a)))
            while col:
                pivot = col.bit_length()
                if pivot not in basis:
                    basis[pivot] = col
                    break
                col ^= basis[pivot]
        if len(faces) > last+len(basis): return size
        last, faces = len(basis), bigger
    raise AssertionError('dimension')

@lru_cache(None)
def cheap(R,D,budget):
    remaining = tuple(f for f in E if f not in D and f not in R)
    ends = {v for e in R for v in e}
    H = tuple(f for f in remaining if ends.isdisjoint(f))
    c = cover(remaining)
    # H is a proper subgraph of Z and is ordinary (Jandhyala, Prop. 4.7).
    return c <= 2*((cover(H)+1)//2) + budget or c <= 2*eta(H) + budget

@lru_cache(None)
def acceptable(R,A):
    # For every D subset A, try D alone and, for pairs, one extra deletion.
    # Other cases follow from adding all endpoints of R to a vertex cover.
    for e in sorted(A):
        if not acceptable(R,A-{e}): return False
    if not cheap(R,A,len(R)): return False
    return len(R)==1 or all(cheap(R,A|{e},3) for e in E if e not in R|A)

def choose(A):
    for e in E:
        M = normal[e]
        if acceptable(frozenset([(0,1)]),frozenset(M[f] for f in A-{e})): return (e,)
    for e,g in combinations(E,2):
        if set(e).isdisjoint(g):
            M = normal[e]
            if acceptable(frozenset([M[e],M[g]]),frozenset(M[f] for f in A-{e,g})): return (e,g)
    return ()

def run(k):
    print('Z cover, eta', cover(E), eta(E),flush=True)
    assert (cover(E),eta(E))==(9,4)
    seen = set()
    counts = [0,0,0]
    types = [0,0,0]
    for S in combinations(E,k):
        if S in seen: continue
        A = frozenset(S)
        orbit = {tuple(sorted(m[e] for e in S)) for m in autos}
        assert S in orbit and not (orbit & seen)
        seen.update(orbit)
        r = len(choose(A))
        if not r: raise AssertionError(S)
        counts[r] += len(orbit)
        types[r] += 1
    assert len(seen)==comb(26,k)
    print('shared edges',k,'single / pair counts',counts[1:], 'orbits',types[1:])

if __name__=='__main__': run(int(sys.argv[1]) if len(sys.argv)>1 else 9)
