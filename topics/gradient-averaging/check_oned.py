"""Exact rational checks of the scalar sign recurrence. Python 3 standard library."""
import sys
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError('Enable assertions.')

zero, one = (F(0), F(1))
grid = (F(1, 4), F(3, 4), F(1), F(3, 2), F(2))


def score(a, b):
    # The optimal doubled gap and a realizing endpoint for this sign pattern.
    p = one / a if a <= b else one / (2 * a - b)
    Y = zero if a <= b else p * (a - b) / b
    return (p * (p + 2 * Y), p, Y)


def forward(h, pat):
    # Record each selected crossing (x), quadratic stay (q) or plateau stay (s).
    a, b, c = (one, one, zero)
    ops = []
    for v, cross in zip(h, pat):
        if cross:
            a /= v - 1
            b, c = (a + c, a + b)
            ops.append('x')
        elif v < 1 and a / (1 - v) < a + v * b:
            a /= 1 - v
            ops.append('q')
        else:
            a += v * b
            ops.append('s')
    return (a, b, ops)


def reverse(h, ops, p, Y):
    G, R, O = (p, Y, zero)
    sign = 1
    path = [(G + R, G, R)]
    for v, op in zip(reversed(h), reversed(ops)):
        if op == 'x':
            G, R, O = ((G + R + O) / (v - 1), O, R)
            sign *= -1
        elif op == 's':
            R += v * G
        else:
            G /= 1 - v
        x, g, y = (sign * (G + R), sign * G, sign * R)
        assert x - v * g == path[-1][0] and abs(x) >= abs(path[-1][0])
        path.append((x, g, y))
    pts = sorted(path + [(zero, zero, zero)])
    assert all((j[1] >= i[1] and j[2] >= i[2] for i, j in zip(pts, pts[1:])))
    return list(reversed(path))


def all_reverse_coeffs(h, pat):
    # Enumerate all extreme choices independently of the forward minimization.
    # Consecutive pairs record the p and Y coefficients of G, R and O.
    pool = [(one, zero, zero, one, zero, zero)]
    for v, cross in zip(reversed(h), reversed(pat)):
        nxt = []
        for a, b, c, d, e, f in pool:
            if cross:
                nxt.append(((a + c + e) / (v - 1), (b + d + f) / (v - 1), e, f, c, d))
            else:
                nxt.append((a, b, c + v * a, d + v * b, e, f))
                if v < 1:
                    nxt.append((a / (1 - v), b / (1 - v), c, d, e, f))
        pool = nxt
    return [(a + c, b + d) for a, b, c, d, e, f in pool]


def main(nmax):
    counts = [0] * 5
    for n in range(1, nmax + 1):
        for h in product(grid, repeat=n):
            counts[0] += 1
            base = one / (1 + 2 * sum(h))
            best = zero
            opt = []
            for pat in product(*[(0, 1) if v > 1 else (0,) for v in h]):
                counts[1] += 1
                k = sum(pat)
                a, b, ops = forward(h, pat)
                costs = all_reverse_coeffs(h, pat)
                counts[2] += len(costs)
                assert (a, b) in costs and all((A >= a and B >= b for A, B in costs))
                s, p, Y = score(a, b)
                path = reverse(h, ops, p, Y)
                assert abs(path[0][0]) == one
                if k == 0:
                    assert s == base
                else:
                    j = pat.index(1)
                    l = n - 1 - pat[::-1].index(1)
                    single = (h[j] - 1) ** 2 / (1 + sum(h[:j])) ** 2 / (1 + 2 * sum(h[j + 1:]))
                    if k == 1:
                        assert s == single
                    if k >= 2 and any((v >= 1 for v in h[l + 1:])):
                        assert s < single
                    if k % 2 == 0 and Y > 0:
                        assert s < max(single, base)
                if s > best:
                    best = s
                    opt = []
                if s == best:
                    opt.append((pat, path, p, Y))
            if best <= base:
                continue
            counts[3] += 1
            m = max((i for i, v in enumerate(h) if v >= 1))
            c = 2 + sum(h[m + 1:])
            for pat, path, p, Y in opt:
                counts[4] += 1
                a = c * p * (path[0][0] - path[-1][0])
                b = p * (path[m][0] - path[-1][0])
                # Check the sign of a sqrt(best) + b without rounding.
                if a >= 0:
                    assert b < 0 and a * a * best < b * b
                else:
                    assert b <= 0 or a * a * best > b * b
        print(n, counts, flush=True)


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
