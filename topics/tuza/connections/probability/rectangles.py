"""Recreate the direct integral enclosures described in the blind review.

All intervals contain their endpoints, in units of 10^-28. Downward division
uses Python floor and upward division negates a floor of the opposite value.
The final tests use integer inequalities. No floating-point bound is assumed.
"""
from fractions import Fraction
from math import isqrt

SCALE = 10**28


class Interval:
    def __init__(self, lo, hi):
        self.lo = lo
        self.hi = hi
        assert lo <= hi

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        b = box(other)
        return Interval(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-box(other))

    def __rsub__(self, other):
        return box(other) + (-self)

    def __mul__(self, other):
        b = box(other)
        products = [x * y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Interval(min(products) // SCALE, -(-max(products) // SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = box(other)
        assert b.lo * b.hi > 0
        return self * Interval(SCALE**2 // b.hi, -(-SCALE**2 // b.lo))


def box(x):
    if isinstance(x, Interval):
        return x
    y = Fraction(x) * SCALE
    return Interval(y // 1, -(-y // 1))


def exp(p):
    # (1+p/N)^N <= exp(p) <= (1-p/N)^(-N), for -N < p < N.
    n = 1 << 22
    assert -n * SCALE < p.lo <= p.hi < n * SCALE
    lo = SCALE + p.lo // n
    hi = -(-(SCALE**2 * n) // (SCALE * n - p.hi))
    for _ in range(22):
        lo = lo * lo // SCALE
        hi = -(-hi * hi // SCALE)
    return Interval(lo, hi)


def strip(j, width):
    return Interval(j * SCALE // width, -(-(j + 1) * SCALE // width))


base = sum(Fraction(1, k * 2**k) for k in range(1, 97))
L = Interval(box(base).lo, box(base + Fraction(1, 97 * 2**96)).hi)
root = isqrt(2 * SCALE**2)
C = (6 - 8 * L) / (6 - 4 * L)
D = (8 - 12 * L) / (24 * Interval(root, root + 1) - 40 + 6 * L)


def integral_upper(x, slope, x0, second):
    # h = slope * (x-x0). Express u,v directly as affine functions of
    # x to avoid enclosing two correlated occurrences of x separately.
    du, dv = 1 + slope, 1 - 2 * slope
    u, v = du * x - slope * x0, dv * x + 2 * slope * x0
    a, b = L * (2 - 3 * u), L * (2 - 3 * v)
    c, d = 3 * L * du, 3 * L * dv

    def term(w, dw, p, minus_dp):
        factor = minus_dp * (w * minus_dp - 2 * dw) if second else w
        return (L * exp(p) * factor).hi

    total = 0
    for j in range(192):
        s = strip(j, 192)
        total += term(u, du, a * s, c * s)
        total += term(v, dv, a + b * s, c + d * s)
    return -(-total // 192)


tests = [
    (26, 86, C, box(Fraction(1, 3)), True, "-2.33"),
    (84, 140, -D, box(Fraction(1, 2)), True, "-0.80"),
    (0, 28, box(Fraction(-1, 5)), box(0), False, "0.893"),
    (140, 200, box(0), box(0), False, "0.913"),
]
for start, stop, slope, x0, second, bound in tests:
    upper = max(integral_upper(strip(i, 200), slope, x0, second)
                for i in range(start, stop))
    print(f"{start}/200 to {stop}/200: upper bound {upper}/{SCALE}")
    assert upper <= SCALE * Fraction(bound)
