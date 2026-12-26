"""Exact certificate and violation for the three-step prefix tests."""
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def minus(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def scale(a, v):
    return tuple(a*b for b in v)


# Inputs h, x, y, u and all comparison slacks use quarter units.
h = (6, 7, 3)
L = ((0, 224, 3, 8), (25, 0, 267, 448),
     (90, 12, 0, 1344), (120, 504, 1176, 0))
M = ((32, 12, -228), (12, 19, -171), (-228, -171, 4755))
assert min(map(min, L)) >= 0
assert list(map(sum, L)) == list(map(sum, zip(*L)))
(a, b, c), (_, d, e), (_, _, f) = M
assert M == tuple(zip(*M))
assert (a, a*d-b*b, a*d*f + 2*b*c*e - a*e*e - b*b*f - c*c*d) == (32, 464, 1218624)


def identity_residual(g):
    # A scalar coordinate. After cancellation all lifted values can be zero.
    x = [0]
    for i, step in enumerate(h):
        x.append(x[-1]-step*g[i])
    y = [x[i]-4*g[i] for i in range(4)]
    slack_sum = sum(L[i][j]*g[j]*(y[j]-y[i]) for i, j in product(range(4), repeat=2))
    block = sum(M[i][j]*(g[i]-g[3])*(g[j]-g[3]) for i, j in product(range(3), repeat=2))
    return 27*(y[3]**2-400*g[3]**2)-2*slack_sum-block


# All basis vectors and their pairwise sums determine a homogeneous quadratic.
for x in product((0, 1), repeat=4):
    if sum(x) in (1, 2):
        assert identity_residual(x) == 0

g = [(34, 14), (-17, 14), (10, 9), (10, 9), (0, 0)]
u = [2311, 1135, 543, 0, 0]
x = [(155, 245)]
for i, step in enumerate(h):
    x.append(minus(x[i], scale(step, g[i])))
x.append((0, 0))
y = [minus(xi, scale(4, gi)) for xi, gi in zip(x, g, strict=True)]
assert y == [(19, 189), (19, 105), (30, 27), (0, 0), (0, 0)]
I = [[u[i]-u[j]-dot(g[j], minus(y[i], y[j])) for j in range(5)] for i in range(5)]
assert min(map(min, I)) >= 0
assert [row[:4] for row in I[:4]] == [[0, 0, 420, 420], [0, 0, 0, 0],
                                      [126, 687, 0, 0], [981, 12, 0, 0]]
X = minus(x[0], y[3])
weak = dot(X, X)-400*dot(g[3], g[3])
strong = weak-2*dot(h, I[3][:3])
assert (weak, strong) == (11650, -290)
print("PASS. The scaled weak and primitive residuals are", weak, "and", strong)
