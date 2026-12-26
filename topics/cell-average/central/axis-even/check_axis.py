"""Exact interval certificate for the n=74 even-axis obstruction. Python 3.10+."""
from fractions import Fraction as F


class Box:
    """Closed rational interval. All division denominators are positive."""

    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = self.lo if hi is None else F(hi)
        if self.lo > self.hi:
            raise ArithmeticError("inverted interval")

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, other):
        b = box(other)
        return Box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        b = box(other)
        p = (self.lo * b.lo, self.lo * b.hi, self.hi * b.lo, self.hi * b.hi)
        return Box(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = box(other)
        if b.lo <= 0:
            raise ArithmeticError("nonpositive denominator")
        return self * Box(1 / b.hi, 1 / b.lo)


def box(x):
    return x if isinstance(x, Box) else Box(x)


def positive(x):
    if box(x).lo <= 0:
        raise ArithmeticError("strict sign failed")


n = 74
m = n // 2
indices = range(m + 1)


def C(i):
    return (i + 1) * (2 * i + 1)


M = C(m)
p = [F(1)]
for i in range(1, m + 1):
    p.append(-p[-1] * (2 * i - 1) / (2 * i))


def secular(t, z):
    # t and z are rational points, with z > M and 0 < t < 1.
    return sum(t * z * (4*i+1) * C(m-i)
               / ((z-C(i)) * (z-C(i-1)) * (z-t*C(m-i)))
               for i in indices) - 1


def coefficients(t, z):
    w = [(2*i+1) * p[i] * z / (z-t*C(i)) for i in indices]
    w.append(Box(0))  # w[-1]
    d = [(w[m-i] - w[m-i-1]) * z / (z-C(i)) for i in indices]
    d = [v / d[-1] for v in d]
    return [(4*i+1) * sum(d[i:]) for i in indices]


def values(t, z, c, s):
    P = [Box(1), s]
    S = [Box(0), Box(1)]
    for v in (P, S):
        for k in range(1, n):
            v.append(((2*k+1)*s*v[-1] - k*v[-2]) / (k+1))
    Q = sum(c[i]*P[2*i] for i in indices)
    D = sum(2*i*c[i]*(P[2*i-1]-s*P[2*i]) for i in range(1, m+1)) / (1-s*s)
    T = sum(c[i]*S[2*i] for i in indices) - s*(sum(c)-Q) / ((1-s*s)*z)
    Fn = ((z-M)*P[n] + sum((4*i+1)*P[2*i] for i in indices)) / z
    G0 = (n+1) * p[m] * (z-t*(M-1)) / z
    return Q, D, T, G0-Fn


def check(t, z, s):
    c = coefficients(t, z)
    positive(values(t, z, c, Box(s.lo))[0])
    positive(-values(t, z, c, Box(s.hi))[0])
    _, D, T, By = values(t, z, c, s)
    positive(-D - 100)
    positive(-By - F(1, 100))
    return T


if __name__ == "__main__":
    left = F("0.999999936")
    right = F("0.999999937")
    z0 = Box("2855.608296632146", "2855.608296632147")
    z1 = Box("2855.608298059905", "2855.608298059906")
    s0 = Box("0.04898605551", "0.04898605552")
    s1 = Box("0.04898603892", "0.04898603893")
    s = Box("0.048985", "0.048987")
    for t, z, r in ((left, z0, s0), (right, z1, s1)):
        if not (0 < t < 1 and z.lo > M and 0 < s.lo < r.lo < r.hi < s.hi < 1):
            raise ArithmeticError("bad input bounds")
        positive(secular(t, z.lo))
        positive(-secular(t, z.hi))
    check(Box(left, right), Box(z0.lo, z1.hi), s)
    positive(-check(Box(left), z0, s0) - F(15, 10**6))
    positive(check(Box(right), z1, s1) - F(2, 10**6))
    print("PASS n=74. One simple axis branch, Q' < -100 and B_y < -1/100.")
    print("PASS T(left) < -15/10^6 and T(right) > 2/10^6.")
