"""Independent rational checks for the three-step norm counterexample.

Run with Python 3.10+ and pass the directory containing the two norm JSON files.
The upper test uses coefficient expansion in the y,v formulation, followed by
Leibniz determinants. It does not require a numerical or symbolic library.
"""

import argparse
from fractions import Fraction as Q
from itertools import permutations
import json
from math import prod
from pathlib import Path


def require(test, label):
    if not test:
        raise ValueError(label)


def vector(values, size):
    require(len(values) == size, "vector length")
    return tuple(Q(value) for value in values)


def sub(xs, ys):
    return tuple(x - y for x, y in zip(xs, ys, strict=True))


def scale(a, xs):
    return tuple(a * x for x in xs)


def inner(xs, ys):
    return sum(x * y for x, y in zip(xs, ys, strict=True))


def sq(xs):
    return inner(xs, xs)


h = Q(14, 9), Q(11, 6), Q(978, 719)
S = sum(h)
D = 1 + S
B = 1 / D**2
eps = Q(1, 500)
q = Q(3, 40)
c = Q(1, 200)
delta = Q(1, 10**14)
rho = Q(1, 20)
b = Q(11, 10000)
sites = range(5)  # 0, 1, 2, 3, minimizer


def lower(data):
    require(vector(data["h"], 3) == h, "lower schedule")
    x = [vector(data["x0"], 3)]
    g = [vector(row, 3) for row in data["g"]]
    f = vector(data["f"], 4) + (Q(0),)
    require(len(g) == 4, "four gradients")
    for j, step in enumerate(h):
        x.append(sub(x[j], scale(step, g[j])))
    x.append((Q(0),) * 3)
    g.append(x[4])
    require(x[3] == g[3] == (1, 0, 0), "last point and gradient")
    y = [sub(x[i], g[i]) for i in sites]
    v = [inner(g[i], y[i]) - f[i] + sq(g[i]) / 2 for i in sites]
    require(not any(v), "zero intercepts")
    positive = []
    for i, j in permutations(sites, 2):
        # Twice the original smooth convex interpolation slack.
        twice = 2 * (f[i] - f[j] - inner(g[j], sub(x[i], x[j]))) - sq(sub(g[i], g[j]))
        require(twice == 2 * inner(sub(g[i], g[j]), y[i]), f"slack identity {i},{j}")
        require(twice >= 0, f"negative slack {i},{j}")
        if twice:
            positive.append(twice / 2)
    radius = sq(x[0])
    require(0 < radius < D**2, "initial squared radius")
    print("Lower interpolation: 20 ordered pairs,", len(positive), "strict")
    print("Smallest positive slack =", min(positive))
    print("D^2 - squared radius =", D**2 - radius)
    lower_score = sq(g[3]) / radius
    print("Scaled squared norm minus B =", lower_score - B)
    # Extending to the left by short positive steps adds sites x0+t*g0.
    # Every increment in slack from such a site has this nonnegative slope.
    for i in sites:
        require(inner(sub(g[0], g[i]), g[0]) >= 0, f"earlier site to {i}")
    extended_gap = D**2 - sq(sub(x[0], scale(-delta, g[0])))
    require(extended_gap > 0, "extended radius")
    print("D^2 minus extended squared radius at delta = 10^-14:", extended_gap)
    return lower_score


def determinant(matrix, n):
    # Leibniz formula for the leading n-by-n block.
    total = Q(0)
    for perm in permutations(range(n)):
        inversions = sum(perm[i] > perm[j] for j in range(n) for i in range(j))
        total += (-1)**inversions * prod(matrix[i][j] for i, j in enumerate(perm))
    return total


def upper(data):
    require(vector(data["h"], 3) == h, "upper schedule")
    require(Q(data["epsilon"]) == eps, "epsilon")
    a = Q(data["multiplier"])
    require(a > 0, "strict multiplier")
    weights = [vector(row, 5) for row in data["lambda"]]
    require(len(weights) == 5, "flow size")
    for i in sites:
        require(min(weights[i]) >= 0, f"nonnegative weights {i}")
        require(sum(weights[i]) == sum(row[i] for row in weights), f"balance {i}")
    print("Upper flow: 5 balanced vertices, all weights nonnegative")
    # One coordinate of X = x0, g0, g1, g2, g3. Build all linear forms
    # separately. Coefficients of monomials accumulate at sorted indices.
    x = [(1, 0, 0, 0, 0)]
    g = [tuple(int(j == i + 1) for j in sites) for i in sites]
    for i, step in enumerate(h):
        x.append(sub(x[i], scale(step, g[i])))
    x.append((0,) * 5)
    coeff = {(i, j): Q(0) for i in sites for j in sites if i <= j}

    def add_product(weight, left, right):
        for r in sites:
            for s in sites:
                coeff[min(r, s), max(r, s)] += weight * left[r] * right[s]

    cap = B + a * eps
    add_product(cap, x[0], x[0])
    add_product(-1 + a, g[3], g[3])
    add_product(-a, g[0], g[0])
    for j in range(3):
        gap = sub(g[j], g[3])
        add_product(-a, gap, gap)
    # The v terms cancel by balance, leaving (g_i-g_j) dot (x_i-g_i).
    for i, j in permutations(sites, 2):
        add_product(-weights[i][j], sub(g[i], g[j]), sub(x[i], g[i]))
    matrix = [[coeff[min(i, j), max(i, j)] / (1 if i == j else 2)
               for j in sites] for i in sites]
    for n in range(1, 6):
        det = determinant(matrix, n)
        require(det > 0, f"leading minor {n}")
        print(f"Leading minor {n} =", det)
    require(B < cap < 1 / (D - q)**2 < Q(1, 25), "uniform cap")
    print("Upper cap =", cap)
    print("1/(D-q)^2 minus upper cap =", 1 / (D - q)**2 - cap)
    require(cap < 1 / (D + delta - q)**2, "longer horizon cap")
    return cap


def constants():
    require(1 < min(h) and max(h) < 2 and 5 < D < 6 and 0 < q < 1, "range")
    require(0 < eps * D**2 < q, "older upper bound")
    require(B > q / 5 > eps / 2, "inner products and values")
    require(eps < Q(9, 200)**2, "sqrt epsilon")
    require(1 / D - eps - Q(9, 200) > Q(11, 100), "projection")
    repair = (h[2] - 1 - q) * c - eps / 2
    saving = Q(22, 100) - q - S**2 * c
    require(repair > 0 and saving > Q(1, 50) and q / 50 < 1, "repair budget")
    print("Scalar repair slack per tau after deficit =", repair)
    print("Guaranteed squared-radius saving per tau =", saving)


def same_dimension():
    # These inequalities also suffice at delta = 0.
    require(eps * D**2 + delta < q, "prefix and far-output cutoff")
    require(1 / D - eps - Q(9, 200) - 2 * delta > Q(11, 100), "prefix projection")
    require(Q(1, 25) + eps < Q(21, 100)**2, "tail gradient")
    w = Q(21, 100) + delta + rho / 5
    require(w < Q(1, 4) and w / 5 < Q(1, 20), "shift")
    backward = b - (1 + rho) * (eps / 2 + 3 * delta)
    forward = rho * (Q(1, 36) - 2 * delta - q / 20) - b
    require(backward > 0 and forward > 0, "two directions of repair")
    require(Q(1, 36) - 2 * delta - q / 20 - b * q > 0, "input values")
    require(2 * rho < Q(1, 5) < Q(22, 100) - q / 16, "strict gain")
    require(q / 5 < 1 and rho * q < 1, "positive denominators")
    print("Same-dimension reverse slack per tau after deficit =", backward)
    print("Same-dimension forward slack per tau after deficit =", forward)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    folder = parser.parse_args().directory
    lo = lower(json.loads((folder / "norm-lower.json").read_text()))
    hi = upper(json.loads((folder / "norm-upper.json").read_text()))
    require(B < lo <= hi, "score order")
    constants()
    same_dimension()
    print("PASS")
