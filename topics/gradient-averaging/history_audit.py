"""Independently audit the rational three-step example using Python 3 alone.

The quadratic certificate is evaluated on scalar samples and polarized. The
lower examples use the squared-distance directional test at each vertex.
Use --sdp to add numerical checks with NumPy, CVXPY and Clarabel.
"""
from fractions import Fraction as Q
from itertools import product


steps = (Q(9, 5), Q(19, 10), Q(6, 5))
average_bound = Q(7, 125)
multipliers = (
    (0, 20, 14, 20),
    (0, 0, 9, 72),
    (3, 0, 0, 127),
    (0, 0, 61, 0),
    (51, 61, 46, 92),
)


def check(ok):
    if not ok:
        raise ArithmeticError("three-step audit failed")


def scalar_gap():
    a, b, c = steps
    p = 1 / (1 + 2 * sum(steps))
    x = Q(1)
    for h in steps:
        x -= h * min(x, p)
        check(x > p)
    baseline = (x - p / 2) * p
    check(baseline == Q(5, 108))
    # Last crossing at 2, only at 0, only at 1, or at 0 and 1.
    y = 1 / (1 + a)
    check(y == 1 - a * y == Q(5, 14))
    r = (b - 1) * (a - 1) / (1 + a * (b - 1))
    check(r == (b - 1) * (a - 1 - a * r) == Q(36, 131))
    cases = ((c - 1, 0), (a - 1, b + c), ((b - 1) * y, c), (r, 0))
    bounds = [radius**2 / (2 + 4 * tail) for radius, tail in cases]
    check(max(bounds) < baseline and bounds[1] == Q(2, 45))
    print("Scalar crossing bounds", *(str(t) for t in bounds))
    return baseline


def axis(i, n):
    return tuple(Q(i == j) for j in range(n))


def combine(x, y, factor=1):
    return tuple(a + factor * b for a, b in zip(x, y))


def minors(table):
    """Use positive pivots and Schur complements to obtain leading minors."""
    n = len(table)
    check(all(len(row) == n for row in table))
    check(all(table[i][j] == table[j][i] for i, j in product(range(n), repeat=2)))
    a = [list(map(Q, row)) for row in table]
    d, outputs = 1, []
    while a:
        check(a[0][0] > 0)
        d *= a[0][0]
        outputs.append(d)
        a = [[v - r[0] * u / a[0][0] for u, v in zip(a[0][1:], r[1:])]
             for r in a[1:]]
    return outputs


def scalar_remainder(coords, values):
    # Work in the original f, g and x variables, with f_star and g_star zero.
    start, *g = coords
    g.append(Q(0))
    x = [start]
    for h, grad in zip(steps, g):
        x.append(x[-1] - h * grad)
    x.append(Q(0))
    f = (*values, Q(0))
    z = (x[1] + 9 * x[3]) / 10
    taylor = f[3] + g[3] * (z - x[3]) + (z - x[3])**2 / 2
    total = average_bound * start**2 - taylor
    for i, row in enumerate(multipliers):
        for j, m in enumerate(row):
            check(m >= 0)
            loss = g[j] * (x[i] - x[j]) + (g[i] - g[j])**2 / 2
            total -= Q(m, 250) * (f[i] - f[j] - loss)
    return total * 20000


def upper_matrix():
    zero = axis(-1, 4)
    for j in range(4):
        check(scalar_remainder(axis(-1, 5), axis(j, 4)) == 0)
    basis = [axis(i, 5) for i in range(5)]
    diagonal = [scalar_remainder(e, zero) for e in basis]
    matrix = [[(scalar_remainder(combine(x, y), zero) - diagonal[i] - diagonal[j]) / 2
               for j, y in enumerate(basis)] for i, x in enumerate(basis)]
    check(minors(matrix) == [1120, 192960, 10080320, 8620375040, 1942370140160])
    print("Polarized certificate matrix")
    for row in matrix:
        print(*(str(t) for t in row))


def trajectory(matrix, x0, gradients, scale):
    def pair(x, y):
        return sum(a * b * m for a, row in zip(x, matrix) for b, m in zip(y, row))
    zero = axis(-1, len(x0))
    check(pair(x0, x0) == 1)
    vertices = (*gradients, zero)
    x, g, f = [x0], [*gradients, gradients[-1]], []
    for h, grad in zip(steps, g):
        x.append(combine(x[-1], grad, -h))
    print("Scaled projection products")
    for point, grad in zip(x, g):
        residual = combine(point, grad, -1)
        for v in vertices:
            # Derivative of squared distance from point at grad towards v.
            check(pair(residual, combine(grad, v, -1)) >= 0)
        print(*(str(scale * pair(residual, v)) for v in gradients))
        f.append(pair(point, grad) - pair(grad, grad) / 2)
    margins = [pair(g[3], combine(v, x[3], -1)) for v in x[:3]]
    x.append(zero)
    g.append(zero)
    f.append(Q(0))
    for i, j in product(range(5), repeat=2):
        dg = combine(g[i], g[j], -1)
        check(f[i] - f[j] >= pair(g[j], combine(x[i], x[j], -1)) + pair(dg, dg) / 2)
    print("Endpoint and suffix products", f[3], *(str(t) for t in margins))
    return f[3], margins


def lower_examples():
    start = axis(0, 2)
    plane, _ = trajectory([axis(0, 2), axis(1, 2)], start,
                          [start, (Q(-1, 2), Q(7, 20)), (Q(1, 10), Q(-3, 20))], 4000)
    check(plane == Q(119, 2000))
    gram = [[10000, 3122, -373, 832], [3122, 2440, -1049, 157],
            [-373, -1049, 877, -81], [832, 157, -81, 134]]
    check(minors(gram) == [10000, 14653116, 3950431560, 32438800929])
    four, margins = trajectory([[Q(m, 10000) for m in r] for r in gram], axis(0, 4),
                               [axis(i, 4) for i in (1, 2, 3)], 100000)
    check([100000 * v for v in margins] == [2895, 69, 1608])
    check(four == Q(951, 20000))
    return plane, four


def numerical():
    """Use a direct Gram formulation with raw f values and an output oracle."""
    import cvxpy as cp
    import numpy as np
    from output_sdp import best

    def direct(h, sigma=None):
        n = len(h)
        size = n + 1 if sigma is None else n + 2
        basis = np.eye(size)
        g = list(basis[1:])
        x = [basis[0]]
        for i, h_i in enumerate(h):
            x.append(x[-1] - h_i * g[i])
        end = x.pop()
        if sigma is not None:
            x.append(sigma @ np.array(x + [end]))
        x.append(np.zeros(size))
        g.append(np.zeros(size))
        f = cp.Variable(size)
        M = cp.Variable((size, size), PSD=True)
        constraints = [M[0, 0] <= 1, f[-1] == 0]
        for i, j in product(range(size), repeat=2):
            if i != j:
                dg = g[i] - g[j]
                loss = g[j] @ M @ (x[i] - x[j]) + 0.5 * dg @ M @ dg
                constraints.append(f[i] >= f[j] + loss)
        if sigma is None:
            target = cp.Variable()
            for i in range(n):
                constraints.append(target <= f[i] - 0.5 * g[i] @ M @ g[i])
        else:
            target = f[-2]
        problem = cp.Problem(cp.Maximize(target), constraints)
        value = problem.solve(solver="CLARABEL")
        check(problem.status == "optimal")
        return value

    err = 0.
    for h in [[1.8, 1.9, 1.2], [.8], [2.1], [1.9, 3.1], [1., 1.2, 1.7, 2.]]:
        C = direct(h)
        predicted = 0.5 * ((C**2 + 2*C)**0.5 - C)**2
        print("Steps", h, "C", C, "affine prediction", predicted)
        for mode in ("last", "convex", "affine"):
            status, t, sigma, _, _ = best(h, mode=mode)
            check(status == "optimal")
            observed = direct(h, sigma)
            err = max(err, abs(observed - t))
            if mode == "affine":
                err = max(err, abs(predicted - t))
            print(mode, "lifted dual", t, "direct primal", observed)
    print("Largest absolute discrepancy", err)
    check(err < 1e-6)


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--sdp", action="store_true")
    args = parser.parse_args()
    baseline = scalar_gap()
    upper_matrix()
    unrestricted, restricted = lower_examples()
    check(baseline < restricted < average_bound < unrestricted)
    print("All exact checks passed.")
    if args.sdp:
        numerical()
