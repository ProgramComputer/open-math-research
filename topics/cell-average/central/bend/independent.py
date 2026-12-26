"""Independent replay by termwise integration in the monomial basis.

Use Python 3.10 or later. No imports from the proposed verifier.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from pathlib import Path


N = 74
T = Q(999999937, 10**9)
S = 2**448
R = S >> 168
GRID = S >> 208


def require(condition):
    if not condition:
        raise ArithmeticError("independent check failed")


class Ball:
    """An enclosure (m +/- r)/S."""
    __slots__ = ("m", "r")

    def __init__(self, m, r=0):
        self.m, self.r = m, r

    def __neg__(self):
        return Ball(-self.m, self.r)

    def __add__(self, y):
        return Ball(self.m+y.m, self.r+y.r)

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        error = abs(self.m)*y.r + abs(y.m)*self.r + self.r*y.r
        # Allow one unit for the product center and one for the radius.
        return Ball((self.m*y.m)//S, error//S+2)

    def times(self, j):
        return Ball(self.m*j, self.r*abs(j))

    def upper(self):
        return abs(self.m)+self.r

    def lower(self):
        return abs(self.m)-self.r


def span(lo, hi):
    # Bound a pair of rational endpoints, rounding both outwards.
    m = (S*lo)//1
    return Ball(m, -((-S*hi)//1)-m)


def exact(x):
    return span(x, x)


ZERO, ONE = exact(0), exact(1)


def c(i):
    return (i+1)*(i+2)//2


def params():
    # Use the endpoint kernel in y by increments, keeping x cumulative.
    def residual(z):
        a, b = 1/z, T/z
        def term(h, i):
            return c(i)/(1-h*c(i))
        return a*b*sum(term(a, N-i)*(term(b, i)-term(b, i-2))
                       for i in range(0, N+1, 2)) - 1
    z0 = Q('2855.608298059905688358230523423073091400823758971248320989534054992915017199082284074920011159200256949006131567')
    lo, hi = z0-Q(1, 10**107), z0+Q(1, 10**107)
    require(lo > c(N) and residual(lo) > 0 > residual(hi))
    return lo, hi


def legendre(n):
    return tuple(exact(Q((-1)**((n-i)//2)*comb(n, (n-i)//2)*comb(n+i, i),
                         2**n)) if (n-i)%2 == 0 else ZERO for i in range(n+1))


def derivative(p):
    return tuple(x.times(i) for i, x in enumerate(p) if i)


def scale(p, h):
    return tuple(x*h for x in p)


def sub(p, q):
    return tuple(x-y for x, y in zip(p, q)) + p[len(q):]


def terms():
    lo, hi = params()
    a = span(1/hi, 1/lo)
    b = span(T/hi, T/lo)
    def D(i):
        return derivative(legendre(i+1))
    def F(i, h):
        return sub(scale(legendre(i), ONE-h.times(c(i))), scale(D(i), -h))
    def kernel(i, t):
        # h D_i / (1-h c_i) for h=t/z
        if i < 0:
            return ()
        return scale(D(i), span(t/(hi-t*c(i)), t/(lo-t*c(i))))
    q = [(kernel(N-i, 1), sub(kernel(i, T), kernel(i-2, T)))
         for i in range(0, N+1, 2)]
    e = exact(Q(1, 2*N))
    B = [((ONE,), F(N+1, b)), (scale(F(N, a), e-ONE), F(1, b)),
         (scale(F(N-2, a), -e), F(3, b))]
    return a, b, q, B


def direct_integrals():
    # Average of A(y) y^l under I or E.
    def moments(A, edge):
        def value(k):
            if k%2:
                return ZERO
            return ONE if edge else exact(Q(1, k+1))
        return tuple(sum((x*value(i+l) for i,x in enumerate(A)), ZERO)
                     for l in range(N+1))

    @lru_cache(None)
    def both(A):
        return moments(A, False), moments(A, True)

    def integral(A, B):
        # Coefficients, in increasing powers of r, of the two integrals
        # of A(y) (B(y)-B(r))/(y-r).
        return tuple(Polynomial(tuple(
            sum((x*m[l] for l,x in enumerate(B[j+1:])), ZERO)
            for j in range(len(B)-1))) for m in both(A))
    return integral


class Polynomial:
    def __init__(self, coefficients):
        self.terms = tuple((i, x.m) for i,x in enumerate(coefficients) if x.m)
        lip = sum(i*x.upper() for i,x in enumerate(coefficients))
        # Power i loses at most i units through repeated rounding.
        # Add one unit for the dot product and one to round its error up.
        self.point = sum(x.r for x in coefficients) + lip//S + 2
        # The derivative bound on the full cell also handles axis boxes.
        self.box = self.point + (lip*R)//S + 1

    def at(self, powers, whole=True):
        v = sum(x*powers[i] for i,x in self.terms)//S
        return Ball(v, self.box if whole else self.point)


def powers(s):
    p = [S]
    for _ in range(N+1):
        p.append(p[-1]*s//S)
    return p


class Term:
    def __init__(self, f, g, integrate):
        self.f, self.g = Polynomial(f), Polynomial(g)
        self.df, self.dg = Polynomial(derivative(f)), Polynomial(derivative(g))
        self.I, self.E = integrate((ONE,), f)

    def at(self, X, Y):
        s, r = self.f.at(X), self.g.at(Y)
        return (self.f.at(X, False)*self.g.at(Y, False),
                self.df.at(X)*r, s*self.dg.at(Y), s,
                self.I.at(X), self.E.at(X))


def totals(values):
    return tuple(sum(column, ZERO) for column in list(zip(*values))[:3])


def check_all():
    a, b, q, B = terms()
    integrate = direct_integrals()
    first = [Term(f, g, integrate) for f,g in q]
    second = [Term(f, g, integrate) for f,g in B]
    pairs = [(i, j, integrate(g, k), integrate(k, g))
             for i,(_,g) in enumerate(q) for j,(_,k) in enumerate(B)]
    centers = [tuple(int(x)*GRID for x in line.split())
               for line in Path(__file__).with_name("centers.txt").read_text().splitlines()]
    require(len(centers)==1406 and sum(y==0 for x,y in centers)==37)
    for i, (x,y) in enumerate(centers):
        require(R < x < S-R and (y==0 or R < y < S-R))
        require(all(max(abs(x-u), abs(y-v)) > 2*R for u,v in centers[:i]))
        X, Y = powers(x), powers(y)
        first_at = [term.at(X, Y) for term in first]
        second_at = [term.at(X, Y) for term in second]
        p, px, py = totals(first_at)
        h, hx, hy = totals(second_at)
        J = px*hy - py*hx
        step = max((hy*p-py*h).upper(), (px*h-hx*p).upper())
        require(step*S < R*J.lower())

        # L = I x I - a E x I - b I x E. Integrate both determinant
        # products separately, without any common-zero simplifications.
        def product(u, v, polynomials):
            sx, Ix, Ex = v[3], u[4], u[5]
            Iy, Ey = (poly.at(Y) for poly in polynomials)
            return sx*((Ix-a*Ex)*Iy-b*Ix*Ey)
        W = ZERO
        for ii,jj,forward,backward in pairs:
            u,v = first_at[ii], second_at[jj]
            W = W + product(u, v, forward) - product(v, u, backward)
        require(J.m*W.m > 0 and W.lower()*10**6 > J.upper())
    print("PASS 1406 boxes, direct determinant integrals, W/J > 1/1000000.")


if __name__ == "__main__":
    check_all()
