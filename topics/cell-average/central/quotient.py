"""Certify the quotient Gram form at selected odd half degrees.

Python 3.10+ with assertions enabled. Only standard-library dependencies.
"""
from math import factorial
from infinity import F, C, B, corner

SCALE = 1 << 512

class Interval:
    """Closed interval represented by endpoints in integer units of 1/SCALE."""
    def __init__(self, lo, hi):
        assert isinstance(lo, int) and isinstance(hi, int) and lo <= hi
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, b):
        return Interval(self.lo + b.lo, self.hi + b.hi)

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        p = [a * x for a in (self.lo, self.hi) for x in (b.lo, b.hi)]
        return Interval(min(p) // SCALE, -((-max(p)) // SCALE))

    def __truediv__(self, b):
        assert b.lo > 0
        return self * Interval(SCALE**2 // b.hi, -((-SCALE**2) // b.lo))


def exact(x):
    return Interval(x * SCALE, x * SCALE)


def bracket(m):
    """Enclose the unique solution in consecutive dyadic grid points."""
    L, R = C(m) * SCALE, (C(m) + 4) * SCALE
    while R - L > 1:
        M = (L + R) // 2
        if corner(m, F(M, SCALE)) > 1:
            L = M
        else:
            R = M
    assert L > C(m) * SCALE
    assert corner(m, F(L, SCALE)) > 1 >= corner(m, F(R, SCALE))
    return Interval(L, R)


def derivative(l):
    """Coefficient intervals of D_l = P'_{l+1}, skipping parity zeros."""
    k = l + 1
    for a in range(l // 2 + 1):
        r = k - 2*a
        numerator = (-1)**a * factorial(2*k - 2*a)
        denominator = 2**k * factorial(a) * factorial(k-a) * factorial(r-1)
        yield r-1, exact(numerator) / exact(denominator)


def kernel(m, z):
    """Q_z divided by z^2, in the monomial basis."""
    q = {}
    for i in range(1, m+1):
        for h, sign in ((i, 1), (i-1, -1)):
            scale = exact(sign) / ((z - exact(C(h))) * (z - exact(B(m-i))))
            for a, u in derivative(2*h-1):
                for b, v in derivative(2*(m-i)):
                    q[a, b] = q.get((a, b), exact(0)) + scale*u*v
    return q


def eliminate(A):
    """Eliminate the first len(A) columns, proving every pivot positive."""
    n = len(A)
    for k in range(n):
        assert A[k][k].lo > 0
        for i in range(k+1, n):
            factor = A[i][k] / A[k][k]
            for j in range(k+1, len(A[i])):
                A[i][j] = A[i][j] - factor*A[k][j]


def moments(m):
    n = 2*m - 1
    z = bracket(m)
    q = kernel(m, z)
    # Only even-even moments can be nonzero by reflection invariance.
    T = {(a, b): (z - exact(2+a+b)) / (z * exact((a+1)*(b+1)))
         for a in range(0, 2*n+1, 2) for b in range(0, 2*n+1-a, 2)}
    for h in range(n+1, 2*n-1):
        # Solve for T( x^(2i) y^(2h-2i) ), 0 <= i <= h.
        A = []
        for i in range(h+1):
            x, y = 2*i, 2*h-2*i
            row = [exact(0)] * (h+2)
            for (a, b), value in q.items():
                if x >= n:
                    u, v = x-n+a, y+b
                else:
                    u, v = x+b, y-n+a
                assert u >= 0 and v >= 0 and u % 2 == v % 2 == 0
                if u+v == 2*h:
                    row[u//2] = row[u//2] + value
                else:
                    row[-1] = row[-1] - value*T[u, v]
            A.append(row)
        eliminate(A)
        for i in reversed(range(h+1)):
            rhs = A[i][-1]
            for j in range(i+1, h+1):
                rhs = rhs - A[i][j]*T[2*j, 2*h-2*j]
            T[2*i, 2*h-2*i] = rhs / A[i][i]
    return T


def check_gram(m):
    n = 2*m - 1
    T = moments(m)
    for u in (0, 1):
        for v in (0, 1):
            indices = [(a,b) for a in range(u, n, 2) for b in range(v, n, 2)]
            eliminate([[T[a+c,b+d] for a,b in indices] for c,d in indices])
    print(f'PASS n={n}, k={2*n},{2*n+1}, theta=0, {n*n} positive pivots', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    for m in range(3,9):
        check_gram(m)
