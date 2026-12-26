#!/usr/bin/env python3
"""Independent exact reconstruction from coordinates.json and dual.json.

Run with Python 3.9+ from any directory. The optional argument is the
directory of the two input files, defaulting to the parent of this folder.
"""

from fractions import Fraction as Q
from itertools import permutations, product
import json
from math import lcm, prod
from pathlib import Path
import sys


SITES = range(5)
STEPS = (Q(14, 9), Q(24, 11), Q(12, 11))
B = 1 / (2 + 4 * sum(STEPS))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def scaled(items, den, count):
    require(type(den) is int and den > 0, "invalid denominator")
    require(len(items) == count and all(type(x) is int for x in items),
            "expected integer coordinates of the stated length")
    return tuple(Q(x, den) for x in items)


def difference(v, w):
    return tuple(a - b for a, b in zip(v, w))


def dot(v, w):
    return sum(a * b for a, b in zip(v, w))


def sq(v):
    return dot(v, v)


def lower(data):
    """Reconstruct the three-step example from the start and gradients."""
    h = scaled(data["h"], data["h_denominator"], 3)
    require(h == STEPS, "different schedule")
    den = data["denominator"]
    d = len(data["x0"])
    require(d == 3, "expected the three-dimensional witness")
    zero = (Q(0),) * d
    x = [scaled(data["x0"], den, d)]
    g = [scaled(v, den, d) for v in data["gradients"]] + [zero]
    f = scaled(data["f"], den, 4) + (Q(0),)
    require(len(g) == 5 and sq(x[0]) == 1, "gradient count or initial radius")
    for k in range(3):
        x.append(difference(x[k], [h[k] * a for a in g[k]]))
    x.append(zero)

    def piece(j, u):
        return dot(x[j], u) - f[j] + sq(difference(u, g[j])) / 2

    slacks = []
    for i, j in product(SITES, repeat=2):
        slack = (f[i] - f[j] - dot(g[j], difference(x[i], x[j]))
                 - sq(difference(g[i], g[j])) / 2)
        require(slack >= 0, f"interpolation fails at {(i, j)}")
        require(slack == piece(j, g[j]) - piece(i, g[j]),
                f"wrong active piece comparison at {(i, j)}")
        if i != j:
            slacks.append((slack, i, j))
    for i in SITES:
        require(dot(x[i], g[i]) - max(piece(j, g[i]) for j in SITES) == f[i],
                f"wrong conjugate value at {i}")
    require(f[3] == Q(1173, 25000) and f[3] > B == Q(99, 2110), "endpoint comparison")
    least, i, j = min(slacks)
    require((least, i, j) == (Q(355679509, 2200000000000000), 3, 2),
            "unexpected minimum off-diagonal slack")
    print(f"25 ordered pairs passed. Minimum off-diagonal slack at ({i},{j}) = {least}")
    print(f"d = {d}, squared radius = {sq(x[0])}")
    print(f"B = {B}, P = {f[3]}, P - B = {f[3] - B}")
    return f[3]


def minor(matrix, size):
    """Compute the leading minor by the determinant permutation formula."""
    rows = range(size)
    total = 0
    for p in permutations(rows):
        count = sum(p[i] > p[j] for i in rows for j in range(i + 1, size))
        total += (-1)**count * prod(matrix[i][p[i]] for i in rows)
    return total


def upper(k, record):
    """Recover the scalar form by polarization and test Sylvester's criterion."""
    D, s = record["D"], record["s"]
    require(type(D) is int and D > 0 and type(s) is int and s > 0, "invalid tilt")
    gamma = Q(s, D)
    flow = record["flow"]
    divergence = [0] * 5
    for i, j, weight in flow:
        require(all(type(a) is int for a in (i, j, weight))
                and i in SITES and j in SITES and weight >= 0, "invalid edge")
        divergence[i] += weight
        divergence[j] -= weight
    require(divergence == [0] * 3 + [-D, D], f"incorrect divergence for k={k}")

    def form(v):
        # One real coordinate of (x0 - x*, g0, ..., g3).
        x0, *g = v
        g.append(0)
        x = [x0 - sum(STEPS[t] * g[t] for t in range(i)) for i in range(4)]
        x.append(0)
        result = B * x0**2 + gamma * g[3] * (x[k] - x[3])
        for i, j, weight in flow:
            result += Q(weight, D) * (g[j] * (x[i] - x[j])
                                       + Q((g[i] - g[j])**2, 2))
        return result

    diag = [form(tuple(int(r == i) for r in SITES)) for i in SITES]

    def entry(i, j):
        v = tuple(int(r == i) + int(r == j) for r in SITES)
        return (form(v) - diag[i] - diag[j]) / 2

    matrix = [[entry(i, j) for j in SITES] for i in SITES]
    den = lcm(*(a.denominator for row in matrix for a in row))
    cleared = [[int(den * a) for a in row] for row in matrix]
    for i, j in product(SITES, repeat=2):
        require(cleared[i][j] == den * matrix[j][i], "matrix or scaling error")
    minors = [minor(cleared, size) for size in range(1, 6)]
    require(all(d > 0 for d in minors), f"nonpositive leading minor for k={k}")
    print(f"k={k} gamma={gamma} scale={den} 5 positive leading minors "
          f"{minors}")
    return gamma


def main(root):
    example = json.loads((root / "coordinates.json").read_text())
    bounds = json.loads((root / "dual.json").read_text())
    witness = lower(example)
    require(len(bounds) == 3, "expected three bounds")
    tilts = [upper(k, record) for k, record in enumerate(bounds)]
    slope = (witness - B) / max(tilts)
    require(slope == Q(40, 20093741), "unexpected slope")
    print(f"Minimum growth per unit of earlier weight >= {slope}")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1])
