"""Rational checks of scalar bounds in the Bessel exclusion. Python 3.10+."""
from fractions import Fraction as R
from itertools import product
from math import factorial


def atanh_upper(x, n):
    start = sum(x ** (2*i+1)/(2*i+1) for i in range(n))
    end = start + x ** (2*n+1)/((2*n+1)*(1-x*x))
    return start, end


def initial_data():
    # Exact decimal constants of the wave. Bound log(16) by summing log(2).
    k = R('3.1415926535897932384626433832795028841971693993751')
    g = R('0.57721566490153286060651209008240243104215933593992')
    lo, hi = atanh_upper(R(1, 3), 64)
    assert R('3.14') < k < R(22, 7) and 0 < g < 1
    z = R(1)
    H = R(0)
    P, U, B, V = R(1), R(0), R(0), R(0)
    for j in range(1, 101):
        z *= R(-256, j*j)
        H += R(1, j)
        P += z
        U += j*z
        B += z*H
        V += j*z*H
    # For all four sums at k>100, use multiplier k^2 and ratio <=256/101^2.
    tail = 2 * 256 * abs(z)
    assert tail < R('1e-60')
    near = tuple(map(R, ('-6.96402', '-1.33651', '-2.88951', '13.88122')))
    for logterm in (8*lo+g, 8*hi+g):
        # Real and imaginary parts of D(16), followed by D'(16).
        assert logterm < 4
        wave = (2*(V-logterm*U)-P, -k*U, -64*(B-logterm*P), 32*k*P)
        assert max(abs(x-y) for x, y in zip(near, wave)) + 400*tail < R('.000005')
    # Bound both diagonal and off-diagonal entries at all 16 vertices.
    # The diagonal entries are convex. The cross term is multiaffine.
    for signs in product((-1, 1), repeat=4):
        a, b, c, d = (x + R(s, 10000) for x, s in zip(near, signs))
        r, i = c/8, d/8
        u, v = r/32 - a/2, i/32 - b/2
        K = 4 + R(1, 1024)
        assert max(K*r*r+u*u, K*i*i+v*v) < 4*R('3.15')
        assert abs(K*r*i+u*v) < 4*R('.01')
    assert 1/(R(2,3)-R(4,9)*2*hi) < R('2.8')
    print("PASS wave, energy, limiting deformation")
    return 2*hi


def large_radii(ln2):
    # Coefficients in the two large-radius estimates.
    assert (R('3.6')*R('.9')/R('3.14'))**2 * R('4.5') < R('2.2')**2
    assert R('.66')*R('3.6')*R(11,7)/R('1.74') < R('2.2')
    assert (R('1.62')*3)**3 * R('.66')**2 < 4**3
    assert R('1.04')*R('2.2')*R(11,7)/R('1.74') < R('2.07')
    assert 2*(R('1.04')*R(2,3)+R('.58'))/((1-R(1,160**2))*R('1.74')) < R('1.5')
    assert R('1.5') + R('1.04')/R('1.74') < R('2.7')
    assert R('.58')/R('1.74') < R('.334')
    assert R('12.64')**2 < 160 < R('12.65')**2
    # Overestimate log(640) by log(1024).
    bound = (R('2.07')/R('12.64') + R('2.7')/160
             + R('.334')/(16*R('12.64'))*(11*ln2+1)
             + R('2.2')/16 + R(4,256))
    assert bound < R('.35')
    assert (R('2.2')+R(1,8))/((2-R(1,256))*(1-R(1,256**2))*R('1.74')) < R('.68')
    assert R('.68')*(2*R('1.08')+R('2.07')/4) < 2
    assert R('.708')**2 > R(1,2)
    assert 4*atanh_upper(R('.708'),20)[1]/R('1.74') < R('2.1')
    assert R('4.2')*2*R('1.415')/R('1.74') < R('6.9')
    assert R('2.07')/(2*R('1.74')) < R('.6')
    for x in (1, R('12.65')):
        total = R(2,16)/x + R(9,256) + R('.6')*x*10*ln2/256 + R('2.2')*x*x/4096
        assert total < R('.34')
    print("PASS large radii")


def numerical_bounds():
    lo, hi = R('2.718'), R('2.719')
    partial = sum(R(1,factorial(j)) for j in range(8))
    assert lo < partial < partial + R(2,factorial(8)) < hi
    assert (600**2 + R('2.8')*2*(24*10**11 + 4*10**10))*hi**22 < 10**23
    assert R(10**23*factorial(16)**2, 44**32) < R('.0012')
    assert R('2.8')*(R('.007')+R('.018')+R('.0001'))+R('.001') < R('.08')
    # Including division by sqrt(ab) >= .75 for the infinite quadrature.
    strip = 4*10**10*hi**29/(lo**69-1)/R('.75')
    left = 196/lo**12
    right = 23*10**5/lo**20
    assert strip < R('1e-6') and left < R('.0013') and right < R('.0048')
    assert strip+left+right < R('.007')
    # .01 sum_{j=-1200}^{2000} (1+exp(-j/100)).
    # Bound exp(-.01) by 1/1.01 in the geometric series.
    assert R('32.01') + R('.01')*hi**12*101 < 165000
    assert R('2e-10')*(10000*R('32.01')+500*165000) < R('.018')
    # Phase difference plus a generous allowance for first-factor rounding.
    angle = R('.125')*R('3.6')/R('1.74') + R('1e-6')
    assert 1-angle*angle/2 > R('.965') and angle < R('.26')
    print("PASS interpolation, quadrature, rounding totals")


if __name__ == '__main__':
    assert __debug__
    large_radii(initial_data())
    numerical_bounds()
