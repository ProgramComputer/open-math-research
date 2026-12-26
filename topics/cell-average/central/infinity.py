"""Finite arithmetic in the no-intersection-at-infinity lemma."""
from fractions import Fraction as F
from math import comb

def C(i):
    return i*(2*i+1)

def B(j):
    return (j+1)*(2*j+1)

def L(i):
    return F(comb(4*i, 2*i), 4**i)

def corner(m, lam):
    return sum((4*i-1)*lam*B(m-i)/
               ((lam-C(i))*(lam-C(i-1))*(lam-B(m-i)))
               for i in range(1,m+1))

def lead(m, lam):
    return sum(i*L(i)*L(m-i)*(4*(m-i)+1)*(lam-C(m))*(lam-1)/
               (m*L(m)*(lam-C(i))*(lam-B(m-i)))
               for i in range(1,m))

def check(m):
    d = next(d for d in range(10,41) if corner(m,F(C(m))+F(d,10)) < 1)
    a = lead(m,F(C(m))+F(d,10))
    assert a < 1
    delta = F(d,10)
    assert (4*m-1) > delta*(4*m-1+delta)/5
    return a, m, d

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    print(max(check(m) for m in range(1,100)))
