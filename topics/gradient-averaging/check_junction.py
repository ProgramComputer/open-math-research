"""Exact coefficient and scalar witness regression for junction.md."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions.")


def verify(d, p, b, y, g, u):
    a = b + 1
    q = p + 2*(d+b)
    h = q-d
    s = p/q
    v = g*y-u
    potential = y*y + 2*d*u + 2*v + d*d*g*g
    assert h > 0 and q > 0
    assert b*b*q - d*d*p == (d+b)*(2*b*b+p*b-p*d)
    alpha = (d+b)/h
    assert 0 < alpha < 1
    def shifted(t):
        return 2*p*t*u + ((1-t)*y-b*g)**2
    coeff = (s*d*d-b*b)/(h*h)
    k = p*(a*q+d*(d-1))/(q*h)
    assert k > 0
    assert s*potential-shifted(alpha) == coeff*(y-h*g)**2+2*k*v
    if coeff < 0:
        assert b > 0
        rad = b/d
        alpha = max(F(0),1-rad)
        c = d*rad**2 + b*(1-alpha) - p*alpha
        assert c > 0
        diff = rad**2-(1-alpha)**2
        assert diff >= 0
        assert rad**2*potential-shifted(alpha) == diff*y**2+2*c*u+2*(rad**2+b*(1-alpha))*v
    if b>0:
        delta = b/(d*p)
        x = -b/d+(p-1)*delta/2
        assert x <= -delta
        assert -delta*x-delta**2/2 == b*b/(2*p*d*d)
    x = 1-(q-1)/(2*q)
    assert x >= 1/q
    assert x/q-1/(2*q*q) == 1/(2*q)


# The recursive example in recursion.md

def prepend(a, p):
    b = a-1
    if 2*b*b+p*b <= p:
        return p+2*a, F(1)
    assert b <= 1
    q = p/b+2
    return q, p/(q*b*b)


if __name__ == '__main__':
    checks=0
    for d,p,b in product((F(i,2) for i in range(2,9)),(F(i,2) for i in range(2,11)),(F(i,4) for i in range(-3,19))):
        for y,g,u in product((F(-1),F(0),F(2)),repeat=3):
            verify(d,p,b,y,g,u)
            checks+=1
    p,t = prepend(F(6,5), F(1))
    assert p == F(17,5) and t == 1
    p,t = prepend(F(19,10), p)
    assert p == F(52,9) and t == F(85,117)
    p,t = prepend(F(9,5), p)
    assert p == F(83,9) and t == F(325,332)
    assert F(5,108) < 1/(2*p) == F(9,166) < F(119,2000)
    print(checks, 'passed')
