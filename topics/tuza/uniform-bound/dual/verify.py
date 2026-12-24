"""Exact primal and dual check of the 215/81 numerical relaxation.

Source files at AaKanrui/math dafa2cb67fde0e1308f706c8b42c87e2c7840f61,
in Tuza/TuzaLean (Certificate.lean, GroupedState.lean, FaceState.lean).
The proposed one-unit improvement per nonsingleton block enters only
as the assumptions g >= z and optionally chargeSlack >= z. No graph
realization of the primal witness or derivation of those assumptions is tested.
"""
from fractions import Fraction as F
from itertools import product


def check(k, tau, a, m, p, D0, alpha, x, c3, D, sigma, r, d, v, b, h, n,
          *, witness=False):
    eta = k - a - m
    T = m - p
    delta = 72*k - 27*tau
    j = 4*k + 6*eta - 2*a - p - tau
    cp = 3*k - tau - 2*j + alpha + 14*eta + sigma
    cu = j + c3 - 5*eta - alpha - sigma
    w = D - c3
    g = delta - 12*eta - 9*r - d - 3*D - 2*alpha - 2*x
    matching = x - v + 2*alpha + r - cp - T + sigma
    u = 3*k - a - tau - alpha
    charge = g + 4*r - 2*u + 2*x
    critical = v + cu + F(3, 2)*c3 - 2*j + 2*D0
    region = alpha + sigma - T
    J = j - D
    y = r + tau + p - 3*(a+m) - h
    ell = 3*(a+m) + J - d - tau - h - b
    z = y - ell
    rhs = 4*(3*k + 3*a + p) + 8*p + 12*k + ell + b + 2*J
    lhs = 12*tau + 4*a + 8*h + 9*y
    assert rhs + 2*(u-x) - lhs == g
    assert rhs + 4*n - lhs == charge - 4*(r-n)
    contribution = (180*eta + 4*alpha + 4*sigma + 53*r + 9*d + 2*v
                    + 4*g + 8*matching + 12*(D-D0) + 15*w + 2*region + 5*charge)
    assert 624*k - 235*tau == contribution + 6*critical
    dual = (65*eta + 2*region + 17*r + 4*d + v + (g-z) + 3*matching
            + 4*(D-D0) + 5*w + 2*charge + (b-J) + (u-x) + 2*critical)
    assert 215*k - 81*tau == dual
    # The graph state has D0 = D. Use the corresponding critical term.
    C = critical + 2*(D-D0)
    N = 3*(a+m) - p + 2*J + u + 4*C - tau
    final = (24*(N+alpha) + 2470*eta + 96*region + 648*r + 142*d +
             10*v + 25*(g-z) + 106*matching + 240*w + 103*(charge-z) +
             114*z + 14*(b-J) + 56*(u-x))
    assert 9130*k - 3440*tau == final
    if witness is True:
        assert N <= -35
    if witness == "pairs":
        assert min(k,tau,a,m,p,D0,alpha,x,c3,D,sigma,r,d,v,b,h,n,
                   eta,T,cp,cu,w,g,matching,u,charge,critical,
                   region,J,y,ell,z,D-D0,b-J,ell-b,u-x,r-n,
                   rhs+2*(u-x)-lhs,rhs+4*n-lhs,p-h-ell-2*z) >= 0
        assert (J,j,cp,cu,z,y,ell) == (21,27,27,33,19,40,21)
        assert 624*k == 235*tau
        assert contribution == 0
        return
    if witness:
        assert min(k,tau,a,m,p,D0,alpha,x,c3,D,sigma,r,d,v,b,h,n,
                   eta,T,cp,cu,w,g,matching,u,charge,critical,
                   region,J,y,ell,z,D-D0,b-J,ell-b,u-x,r-n,
                   rhs+2*(u-x)-lhs-z,rhs+4*n-lhs-z,p-h-ell) >= 0
        assert D0 == D
        assert (J, j, cp, cu, z, y, ell) == (104,150,93,139,0,336-h,336-h)
        assert 215*k == 81*tau
        assert dual == 0


if __name__ == '__main__':
    # All expressions above are homogeneous linear forms of these inputs.
    for i in range(17):
        check(*(int(i == j) for j in range(17)))
    print("Both dual identities and both uncombined coloring rows passed on 17 basis vectors.")
    for alpha,h in product(range(58),range(233)):
        check(972,2580,243,729,672,46,alpha,93-alpha,46,46,57-alpha,0,0,0,104,h,0,
              witness=True)
    print("Exact primal optimum 215/81. All 13,514 integer choices in the equality family passed.")
    check(235,624,54,181,181,6,0,27,6,6,0,0,0,0,21,60,0,witness="pairs")
    print("With only size-three and larger savings, 624/235 remains feasible.")
