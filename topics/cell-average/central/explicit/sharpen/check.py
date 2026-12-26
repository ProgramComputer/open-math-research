"""Rational upper bounds for the mixed sums. Run with assertions enabled."""
from fractions import Fraction as Q
from math import factorial, isqrt

pi = Q("3.142")
step = 10**10


def root(x):
    # Strict upper bound.
    return Q(isqrt(int(x * step**2))+1, step)


def tau(x):
    return Q("2.5") if x < 1 else root((2*x+1)/(2*x-1))


def estimate(R, L, U):
    """Assume R is fixed and L <= S <= U."""
    J = {512: Q("6.24"), 8192: Q("9.02")}[R]
    w = root(R)
    M = 2*w+pi
    B = min(4, root(1+4/L**2)) if L else 4
    eta = Q("1.03") * (min(1, Q(".8")*tau(L)*root(1/L)) if L else 1)
    z = Q("2.5") if L >= 8 else Q(3)
    z1 = min(z, Q("1.002")*tau(L)+Q("2.84")/L) if L >= 1 else z
    D1 = Q("1.125")*min(z*M, z1*M+4*z, U*(Q(".585")*J**2+Q("1.84")+2*(J+2)/R))
    f = root(Q("2.17")*U*z)
    D2 = Q("1.125")*(4*f+z*pi)
    H = Q("1.26")*min(3*z1*w, U*(Q("1.17")*(2*J+1)+Q(4,R)))
    C = Q("1.01")*f
    E = pi*U + min(Q("1.83")*root(U)*(J+Q("3.04")),Q("1.51")*M)
    a = Q("1.01")*eta*(D1+D2+H+C+E)/R
    b = Q("1.04")*B*(Q(".91")*pi*U*tau(L)*w/R+Q("6.5"))/R
    return a, b


def verify(R, lo, hi, both, first=None, second=None):
    L, hi = Q(lo), Q(hi)
    top = [Q(0)]*3
    while L < hi:
        U = min(hi, L + Q(2**max(0, int(L).bit_length()-1),256))
        a, b = estimate(R, L, U)
        top = list(map(max, top, (a+b, a, b)))
        L = U
    print(R, lo, hi, [float(x) for x in top])
    for t, bound in zip(top, (both, first, second)):
        if bound is not None:
            assert t < Q(bound)


if __name__ == "__main__":
    for h, value in (("0.694", 2), ("6.24", 512), ("9.02", 8192)):
        assert sum(Q(h)**i/factorial(i) for i in range(40)) > value
    assert sum(root(Q(1, i**3)) for i in range(1, 17))+Q(1, 2) < Q("2.625")
    verify(512, 0, 16, ".273")
    verify(512, 16, 128, ".170")
    verify(512, 128, 512, ".300")
    verify(8192, 0, "4105", ".041")
    verify(8192, 0, "8201", ".065", ".032", ".034")
    verify(8192, 0, "9503", ".073")
