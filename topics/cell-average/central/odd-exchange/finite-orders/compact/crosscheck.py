"""Exact consistency checks for the finite angular reduction, outside the certificate."""

from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from exact import B, C, Transfer, at, moment


def projected(X, zeta, v):
    """Recover the tilted projection by evaluating moments of divided differences."""
    m = len(X.w) - 1
    f = at(X.P[m], X.V) - zeta * X.c[m]

    def derivative(poly):
        d = {}
        for i, a in poly.items():
            for k in range(i):
                d[k] = d.get(k, 0) + a * X.V**(i-1-k)
        return f * v*v * moment(d, X.weight)

    start = (zeta + X.weight*f + derivative(X.P[m])) / at(X.P[m], X.V)
    return [start * X.w[i] - derivative(X.W[i]) for i in range(m+1)]


def channels(m, x, u, t, rev):
    """Compare (3) with the direct two mixed sums of the odd projection."""
    n, M = 2*m, C(m)
    assert x*x + u*u == 1
    y = F(5, 13)
    sigma = 1 + 2*t
    z = M + t*sigma
    wx, wy = (t, F(1)) if rev else (F(1), t)
    gap = z/wx - M
    d = u/(n*x)
    k = gap*d
    X, Y = Transfer(m, x, wx/z, False), Transfer(m, y, wy/z, False)
    D = projected(X, gap*d*d, u)
    p = at(X.P[m], X.V)
    q = u*X.c[m]/(x*n)
    assert D[m] == (1 + k*k)/(n + gap)

    rx, ry = F(91, 90), F(78, 79)   # The identity holds for arbitrary positive scales.
    astar = wx*rx*(1 + k*k)
    top = wy*ry
    h1 = q2 = F(1)
    h2 = q1 = F(0)
    direct = F(0)
    zero, inf, retain, switch = [], [], [], []

    for r in range(n, 2, -1):
        h1, q1 = x*h1-u*q1, (u*h1+x*q1)*(r-1)/r
        h2, q2 = x*h2-u*q2, (u*h2+x*q2)*(r-1)/r
        if r % 2 == 0:
            continue
        i, j = (r-1)//2, (n-r+1)//2
        l, G = F(i, m), M - B(i-1)
        assert h1*q2-h2*q1 == l
        omega = G/(G+gap)
        a = (M-B(i))/(z-wx*B(i))
        b = (M-C(j))/(z-wy*C(j))
        V = t*sigma*(z-t)*(4*i+1)/((z-wy*C(j))*(z-wx*B(i)))
        Vmax = F(M*(4*i+1), (M-C(j))*(M-B(i)))
        assert V == Vmax * t*sigma*(z-t)/M*a*b
        corrected = X.w[i] - X.w[m] * D[i]/D[m]
        direct += V*(corrected*Y.theta[j] + top*D[i]*Y.c[j]/astar)

        eta = 1-F(2*i, G)
        a0, b0 = h1/(d*G)+eta*q1/l, h2/(d*G)+eta*q2/l
        a1, b1 = q1/l, q2/l
        xx = omega*a0+(1-omega)*a1
        yy = omega*b0+(1-omega)*b1
        assert X.w[i] == p*yy + q*xx
        assert D[i] == d*(xx+k*yy)
        assert corrected == (p-k*q)*(yy-k*xx)/(1+k*k)
        assert yy-k*xx == omega*(b0-k*eta*a1)+(1-omega)*(b1-h1-k*a1)

        def entry(A, B_, R, S):
            return Vmax*x*(wx*(p-k*q)*(S-k*R)*Y.theta[j]
                           + wy*(ry/rx)*d*(A+k*B_)*Y.c[j])/(1+k*k)
        zero.append(entry(a0, b0, eta*a1, b0))
        inf.append(entry(a1, b1, a1, b1-h1))
        retain.append(a if rev else b)
        switch.append(omega)

    assert retain == sorted(retain, reverse=not rev)
    assert switch == sorted(switch)
    mixed = F(0)
    for j in range(1, m):
        i = m-j
        a = (M-B(i))/(z-wx*B(i))
        b = (M-C(j))/(z-wy*C(j))
        om = switch[j-1]
        mixed += a*b*(om*zero[j-1]+(1-om)*inf[j-1])
    assert direct*x*M/((z-t)*wy*sigma) == mixed

    # Hold one direction fixed. Compare the running suffix extrema with
    # explicit enumeration over every possible retained interval and switch.
    q0 = qi = best_tail = best_delta = best_switch = F(0)
    for j in reversed(range(m-1)):
        q0 += zero[j]
        qi += inf[j]
        best_tail = max(best_tail, q0)
        best_delta = min(best_delta, q0-qi)
        best_switch = min(best_switch, qi+best_delta)
    assert q0-best_tail == min(sum(zero[:p]) for p in range(m))
    assert best_switch == min(sum(inf[p:q])+sum(zero[q:])
                              for p in range(m) for q in range(p, m))

    # Integrate the relaxed switch probabilities exactly using finite differences.
    if rev:
        def masses(v):
            return [b-a for a,b in zip([F(0)]+v, v+[F(1)])]
        relaxed = sum(p*q*(sum(inf[a:max(a,b)]) + sum(zero[max(a,b):]))
                      for a,p in enumerate(masses(retain))
                      for b,q in enumerate(masses(switch)))
        assert relaxed == sum(h*(s*z+(1-s)*w)
                              for h,s,z,w in zip(retain,switch,zero,inf))
        assert relaxed >= best_switch
    else:
        weights = [F(1)]+retain+[F(0)]
        relaxed = sum((a-b)*sum(zero[:p])
                      for p,(a,b) in enumerate(zip(weights, weights[1:])))
        assert relaxed == sum(h*z for h,z in zip(retain,zero))
        assert relaxed >= q0-best_tail


def stencil():
    """Test exact polynomial reproduction for the 22-point stencil."""
    assert sum(F(comb(2*i, i), 4**i) for i in range(2, 11)) < F(221, 100)
    for v in (F(0), F(1, 5), F(1, 2), F(5, 7), F(1)):
        for d in range(22):
            p = [F(j)**d for j in range(-10, 12)]
            a,b = 1-v, v
            y = F(0)
            for j in range(11):
                y += a*p[10-j]+b*p[11-j]
                p = [(2*m-l-r)/4 for l,m,r in zip(p,p[1:],p[2:])]
                k = j+1
                a *= (k*k-(1-v)**2)/(k*(k+F(1,2)))
                b *= (k*k-v*v)/(k*(k+F(1,2)))
            assert y == v**d
    peak = 1
    for j in range(11):
        peak *= (j+F(1,2))**2
    assert peak / factorial(22) <= F(1, 2**22)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    count = 0
    for m in (2, 3, 5, 8, 13, 16):
        for x,u in ((F(4, 5), F(3, 5)), (F(24, 25), F(7, 25))):
            for t in (F(1, 9), F(3, 4), F(99, 100), F(1)):
                for rev in (False, True):
                    channels(m, x, u, t, rev)
                    count += 1
    stencil()
    print(f"PASS {count} rational mixed sums and 110 stencil identities")
