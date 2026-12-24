"""A linear triple system with the three-point local avoidance profile."""
from itertools import combinations

def subsets(items):
    for k in range(len(items) + 1):
        yield from map(frozenset, combinations(items, k))

def packing(lines):
    return max(len(p) for p in subsets(lines) if len(frozenset().union(*p)) == 3 * len(p))

def cover(lines):
    return next(len(c) for c in subsets(range(1, 8)) if all(c & e for e in lines))

fano = {frozenset((i, j, i ^ j)) for i, j in combinations(range(1, 8), 2)}
assert len(fano) == 7
assert all(len(a & b) == 1 for a, b in combinations(fano, 2))
B = frozenset((1, 2, 3))
C = fano - {B, frozenset((1, 4, 5))}
assert len(C) == 5
for S in subsets(B):
    R = {e for e in C if not S & e}
    assert packing(R) == int(S != B)
    assert cover(R) == min(2, 3 - len(S))
    print(sorted(S), packing(R), cover(R))
