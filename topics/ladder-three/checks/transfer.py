"""Reconstruct the generating function from incidences, without the Lean piece list."""

from itertools import combinations
import sympy as sp

t, z = sp.symbols("t z")
edges = [3 << (2 * i) for i in range(4)] + [5 << i for i in range(6)]
pieces = []
for k in range(1, 4):
    for E in combinations(edges, k):
        mask = 0
        for e in E:
            mask |= e
        if mask & 3 and sum(bool(i & j) for i, j in combinations(E, 2)) >= k - 1:
            pieces.append(mask)
assert len(pieces) == 23


def row(start):
    values = {}

    def fill(mask, weight):
        if mask & 3 == 3:
            w = mask >> 2
            other = ((w & 21) << 1) | ((w & 42) >> 1)
            key = min(w, other)
            values[key] = values.get(key, 0) + weight
            return
        bit = 2 if mask & 1 else 1
        fill(mask | bit, weight)
        for piece in pieces:
            if piece & bit and not piece & mask:
                fill(mask | piece, t * weight)

    fill(start, 1)
    return values


states = [0]
for i in states:
    for j in row(i):
        if j not in states:
            states.append(j)
assert sorted(states) == [0, 1, 3, 5, 7, 13, 15, 21, 23, 31, 63]
assert row(13) == row(15)
T = sp.Matrix([[row(i).get(j, 0) for j in states] for i in states])
A = sp.eye(len(states)) - z * T
lag = [
    1 + 2 * t,
    13 * t,
    t * (7 + 4 * t - t * t),
    t * (1 - t - 4 * t * t),
    -t * t * (2 + 11 * t + t * t),
    -(t**3) * (9 + 2 * t),
    -(t**3) * (2 - 4 * t + t * t),
    2 * t**4,
    0,
    t**5,
]
den = 1 - sum(c * z**j for j, c in enumerate(lag, 1))
num = 1 - t * z - 4 * t * z**2 - (t + t**2) * z**3 + t**3 * z**5 + t**3 * z**6
assert sp.expand(A.det(method="domain-ge") - den) == 0
assert sp.expand(A[1:, 1:].det(method="domain-ge") - num) == 0
print("23 pieces, 11 states, determinant and empty-state cofactor verified.")
