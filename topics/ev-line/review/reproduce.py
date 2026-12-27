#!/usr/bin/env python3
"""Independent exact check of the three-station example for issue 814.

Run with Python 3.8+ from the standard library. The input data are just
the grid, the two population vectors and the proposed voltages. All
rates, objective values and linear certificate coefficients are derived.
"""

from fractions import Fraction as F
from math import isqrt

FEEDER = 238
LOWER = (216**2, 192**2, 192**2)
UPPER = (FEEDER**2,) * 3
PARKING = 2000
POWER = 4000
CAP = 10
STATES = (
    ((24, 1560, 484), (FEEDER, 216, 195, 192)),
    ((147, 1764, 507), (FEEDER, 216, 196, 192)),
)
# The 7 coordinates are (d0, d1, d2, d3, c1, c2, c3).
BASIS = tuple(tuple(F(i == j) for j in range(7)) for i in range(7))


def check(condition, failure):
    if not condition:
        raise ArithmeticError(failure)


def root(x):
    r = F(isqrt(x.numerator), isqrt(x.denominator))
    check(r > 0 and r*r == x, "rate has no positive rational square root")
    return r


def dot(a, b):
    check(len(a) == len(b), "inconsistent dimensions")
    return sum(x*y for x, y in zip(a, b))


def show(xs):
    return "(" + ", ".join(map(str, xs)) + ")"


def loads(w):
    """Solve (2.3)-(2.4) from the leaf up. All r and x are one.

    d[j] and c[j] denote W_jj and W_{j-1,j}. The loss on the
    incoming edge is outside the receiving bus's subtree.
    """
    d, c = w[:4], (None,) + w[4:]
    active = [F(0)] * 4
    reactive = [F(0)] * 4
    for j in (1, 2, 3):
        active[j] = (d[j-1] - 2*c[j] + d[j]) / 2
        reactive[j] = (d[j-1] - 2*c[j] + d[j]) / 2

    total = [F(0)] * 4
    for j in (3, 2, 1):
        downstream = sum(total[j+1:]) + sum(active[j+1:])
        total[j] = c[j] - d[j] - downstream - sum(reactive[j+1:])

    for j in (1, 2, 3):
        P = sum(total[j:]) + sum(active[j+1:])
        Q = sum(reactive[j+1:])
        check(c[j] - d[j] == P + Q, "failed original balance")
    return tuple(total[1:])


def edge_form(v, j, w):
    """Evaluate the matrix on (V_j, -V_{j-1}), nonnegative by PSD."""
    return (v[j]**2 * w[j-1] - 2*v[j]*v[j-1] * w[3+j]
            + v[j-1]**2 * w[j])


def audit(n, v):
    check(v[0] == FEEDER, "inconsistent feeder")
    check(all(isinstance(k, int) and 0 < k <= PARKING for k in n),
          "invalid population")
    d = tuple(F(x*x) for x in v)
    c = tuple(F(v[j-1]*v[j]) for j in (1, 2, 3))
    w = d + c
    for j in (1, 2, 3):
        check(0 < LOWER[j-1] <= d[j] <= UPPER[j-1], "voltage outside bounds")
        check(c[j-1] > 0 and c[j-1]**2 == d[j-1]*d[j],
              "edge is not a positive rank-one voltage product")

    power = loads(w)
    p = tuple(x/k for x, k in zip(power, n))
    check(all(0 < x < POWER for x in power), "power cap or sign")
    check(all(0 < x < CAP for x in p), "rate cap or sign")
    s = tuple(map(root, p))
    a = tuple(1/x for x in s)
    for r, weight in zip(s, a):
        # Compare coefficients in t = sqrt(q) of the tangent excess
        # 2*r + weight*(t^2 - r^2) - 2*t = weight*(t - r)^2.
        check((2*r-weight*r*r, -2, weight) ==
              (weight*r*r, -2*weight*r, weight), "utility identity")

    # Compute a·loads(W) as a linear form in all seven independent
    # matrix entries. Cancel its three off-diagonal coefficients by
    # adding positive multiples of the PSD forms. On the remaining
    # diagonals only the fixed feeder and active floors can contribute.
    coeff = tuple(dot(a, loads(e)) for e in BASIS)
    b = tuple(coeff[3+j] / (2*v[j]*v[j-1]) for j in (1, 2, 3))
    check(all(x > 0 for x in b), "negative or zero PSD multiplier")
    check(all(edge_form(v, j, w) == 0 for j in (1, 2, 3)), "PSD slack")

    def corrected(u):
        return dot(a, loads(u)) + dot(b, tuple(edge_form(v, j, u) for j in (1, 2, 3)))

    h = tuple(map(corrected, BASIS[:4]))
    for e in BASIS:
        check(corrected(e) == dot(h, e[:4]), "linear identity failed")
    check(dot(a, power) == dot(h, d), "witness does not attain the bound")
    for j in (1, 2, 3):
        check(h[j] <= 0 and h[j]*(d[j] - LOWER[j-1]) == 0,
              "diagonal coefficient incompatible with the floor")

    # Auxiliary scope check. Reducing V1 alone by a small epsilon
    # would be strictly profitable if its lower bound were slack.
    gain = a[0]*(4*v[1]-v[0]-v[2]) - a[1]*v[2]
    check(gain == -2*v[1]*h[1] > 0, "uniform-floor variation")

    print("counts", show(n), "voltages", show(v))
    print("  powers", show(power), "rates", show(p), "objective", 2*dot(n, s))
    print("  marginal utilities", show(a), "PSD multipliers", show(b))
    print("  diagonal coefficients", show(h), "uniform-floor derivative", gain)
    return p


def main():
    check(all(x < y for x, y in zip(STATES[0][0], STATES[1][0])),
          "population order")
    py, pz = (audit(n, v) for n, v in STATES)
    delta = pz[2] - py[2]
    check(delta > 0, "no reversal at station 3")
    print("PASS. Station 3 per-vehicle rate increases by", delta)


if __name__ == "__main__":
    main()
