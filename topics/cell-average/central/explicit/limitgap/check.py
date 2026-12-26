"""Check numerical majorants in the effective radial comparison.

Only Python's standard library is required. These rational comparisons assume
the analytic reductions in the accompanying proof.
"""
from fractions import Fraction as Q
from math import factorial

def r(x):
    return Q(str(x))


def transfer():
    eps = Q(1, 2**20)
    theta = 513*eps
    z = 1+20*r(.694)
    assert 513*theta < r(.252)
    assert 1/(1-theta**2/6) < 1+r(.043)*eps
    # Exponential remainder and the two product estimates.
    assert 1/(2*(1-theta/3)) < r(.501)
    assert 1+Q(1, 18)+r(.501)*theta*z < r(1.07)
    assert Q(1, 2)+theta/8+Q(1, 6)+r(.501)*theta*z < r(.68)
    assert r(22.65)**2 > 513 and r(1.415)**2 > 2
    assert (Q(1, 2)+theta/8)*r(1.41) < r(.706)
    assert r(.501)*theta*z*r(22.65) < r(.085)
    assert theta < r(.0222)**2
    assert (r(.0222)*3*r(1.415)+r(1.831))/6 < r(.322)
    assert r(.706)+r(.085)+r(.322) < r(1.2)

    assert 6*513*r(2.24)*eps < r(.007)
    assert 1/(1-r(1.007)*eps) < r(1.001)
    assert (r(1.007)+r(.126))*r(1.001) < r(1.2)
    assert r(1.2)+r(2.5)*r(1.01)+r(1.07)*r(1.42) < r(5.5)
    assert r(.044) > r(.043)+12*eps*(1+r(.043)*eps)


def mixed():
    pi = r(3.142)
    # Grid, pointwise, and short-end estimates.
    assert r(1.26) > Q(5, 4)*(1+r(1.01)/2**20)
    assert (r(.68)+r(.044)+1)*r(1.5) < 3
    assert (r(1.2)+r(.044)*r(1.41)+r(.8))**2*r(1.5) < 9
    assert r(1.07)+r(1.2)+r(1.043)*r(1.001) < 4
    assert 2*(r(1.07)+r(1.2)+r(4.1)*r(1.001)) < 15
    assert r(5.5)+r(1.42)+r(.043)*r(1.01) < r(7.2)
    assert 2*(r(5.5)+r(4.1)*r(1.01)) < 20
    assert (2+14+6)*r(1.42)+2*(r(5.5)+2*r(1.42)) < 50
    assert 3*r(1.42)**2 < r(2.6)**2
    assert ((r(2.5)+Q(2, 3))*r(1.42))**2 < 3*r(2.6)**2

    assert r(1.26)*(r(2.07)*514+r(1.2)*r(2.24))*r(2.6)*pi < 11100
    assert r(1.26)*r(1.001)*23*(50+r(14.4)) < 1900
    assert r(1.26)*r(1.001)*23*r(40.2) < 1200
    c = r(1.26)*23*(3*r(1.01)+4*r(1.41))
    assert 2*c < 515
    assert c+r(1.26)*(3*r(1.01)*r(4.48)+15*r(2.24)) < 320

    for ar, ac in [(r(2.24), 1), (1, r(2.24))]:
        assert r(2.6)*pi*ar+6*ac < 25
    assert 23*r(1.42) < 33
    assert 33+r(1.83)*23+r(2.24) < 80
    assert 514*r(2.6)*pi+33*4+2*r(2.21)*23 < 4500
    assert 33*4+r(2.21)*23+6*r(2.24) < 205
    assert 11100+1200+515+80*(15+6+2)+4500 <= 20000
    assert 1900+320+80*(r(3.1)+2+3)+205 <= 3200
    assert 80*(r(.5)+1) <= 120


def leading():
    eps = Q(1, 2**20)
    g = 1+2*eps**2
    assert g*(2*eps*r(2.24)+(2*eps+r(.127))*r(2.24)**2) < 1
    assert 1+g*r(2.24)*(513+2*eps+r(1.501)*r(.252)) < 1160
    assert r(2.24)*(1026+2*eps+2*g*r(.252)+r(.4))+r(1.2) < 2400
    assert Q(2, 3)-Q(4, 9)*r(.694) > r(.358)
    assert (20+5*20*r(.694))*eps < r(.001)
    assert (1+4*eps)/r(.357) < r(2.81)
    assert 4/r(.357)+20/r(.357)**2 <= 170
    assert 5/r(.357)**2 <= 40
    for k, j, goal in [(120, 0, 340), (3200, 40, 10000), (25000, 170, 75000)]:
        assert r(2.81)*k + 25*j <= goal


if __name__ == "__main__":
    assert sum(r(.694)**k/factorial(k) for k in range(10)) > 2
    transfer()
    mixed()
    leading()
    for j in (20, 21, 22, 23, 24, 26, 28, 32, 36):
        L = j*r(.694)
        independent = (120*L**2+3200*L+25000)/2**j
        normalized = (340*L**2+10000*L+75000)/2**j
        if j == 22:
            assert normalized < r(.074)
        print(f"2^{j}   independent {float(independent):.8g}   normalized {float(normalized):.8g}")
