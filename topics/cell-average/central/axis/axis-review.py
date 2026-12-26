"""Axis review. Exact checks and a numerical comparison with finite.py.

The comparison uses NumPy trigonometry and the original coefficient data. This numerical
comparison is supplementary. The error allowances in the proof apply to
finite.py itself.
"""
from fractions import Fraction as Q
from math import isqrt, pi

import numpy as np

import finite


def symbolic(m):
    """Test the normalizations and contraction at z = M + 1/2 over QQ."""
    from math import comb
    from sympy import QQ, ring
    poly, x, y = ring("x,y", QQ)

    def b(i):
        return QQ(comb(2*i, i), 4**i)

    def B(i):
        return (i+1)*(2*i+1)

    def mean_diff(f):
        """Integral in the first slot of the divided difference of f."""
        return sum(c*sum(x**(i-1-a)*QQ(1, a+1) for a in range(0, i, 2))
                   for (i, _), c in f.items() if i)

    M = m*(2*m+1)
    z = M + QQ(1, 2)
    P = [poly.one, x]
    for i in range(1, 2*m):
        P.append(((2*i+1)*x*P[-1]-i*P[-2])/(i+1))
    D = [p.diff(x) for p in P]
    U = [z*p/(z-p.subs(x, 1).coeff(1)) for p in D]
    kernel = sum((U[2*i]-U[2*i-2])*U[2*m-2*i+1].compose(x, y) for i in range(1, m+1))
    kappa = 1/kernel.subs([(x, 1), (y, 1)]).coeff(1)

    a, k, h = {m: QQ(1)}, [QQ(1)], [z/(z-1)]
    total, e = QQ(0), [QQ(0)]
    for j in range(1, m):
        i, w, eps = m-j, 4*j+1, (-1)**j
        C, r = i*(2*i+1), b(m)/b(i)
        g = C/(M*r*r)
        v = eps*w*(z-M)*r*z/((z-C)*(z-B(j-1)))
        q = v/(z-B(j))
        a[i] = eps*(z-M)*(z-1)/(z-C)*(
            (2*j+1)*b(j)/(z-B(j)) + (2*j-1)*b(j-1)/(z-B(j-1)))
        k.append(v-w*(total+1/(z-1)))
        total += q
        h.append(g*v)
        e.append(g*q)
    H = sum((h[j]+(4*j+1)*sum(e[j:]))*P[2*j] for j in range(m))
    V = sum(k[j]*P[2*j] for j in range(m))
    A = sum(a[i]*D[2*i] for i in range(1, m+1))
    assert H.compose(x, y)*(z*D[2*m].diff(x).subs(x, 0).coeff(1)/(z-M)) == kernel.diff(x).subs(x, 0)
    assert A*z**2 == kernel.subs(y, 0)*(z-M)*(z-1)

    # Test the claimed density on every monomial up to degree m-1.
    rho = z/((-1)**m*b(m)*(z-M))
    for t in range(m):
        lhs = sum(c*((QQ(1, u)-1/z)*(QQ(1, v+2*t+1)-1/z)-kappa)
                  for (u, v), c in kernel.items())
        rhs = sum(c*QQ(1, u+2*t+1) for (u, _), c in V.items())
        assert lhs == -rho*rhs

    # Use the scalar recurrence for each reset solution, then reduce modulo A.
    R = poly.zero
    factor = sum(a.values()) - (1-x**2)*mean_diff(A)
    for j in range(m+1):
        S = poly.zero
        for i in range(1, m+1):
            prev, now = poly.one, x
            for n in range(2*i+1, 2*j):
                prev, now = now, ((2*n+1)*x*now-n*prev)/(n+1)
            S += a[i]*(now if j > i else poly.one)
        if j < m:
            R += k[j]*S
    assert (S-factor*P[2*m]) % A == 0
    assert (R-factor*V-(1-x**2)*mean_diff(V*A)) % A == 0


def reverse_rows(m, x, r):
    """First rows of all maps from 2j to 2m, obtained by right multiplication."""
    u = np.ones((m+1, len(x)))
    v = np.zeros_like(u)
    p, q = u[m], v[m]
    for l in range(2*m-1, 1, -1):
        p, q = x*p + r*q, (x*q-r*p)*l/(l+1)
        if l % 2 == 0:
            u[l//2], v[l//2] = p, q
    return u, v


def independent(m, k, intervals):
    theta = np.linspace(0, pi/2, k*m+1)
    x, r = np.cos(theta), np.sin(theta)
    u, v = reverse_rows(m, x, r)
    a, w, h = (np.array(t) for t in zip(*intervals))
    current = np.ones_like(x)
    prev = derivative = np.zeros_like(x)
    # Weighted prefixes of the Legendre values and r times the derivatives.
    values = w[:, :1]*current
    H = h[:, :1]*current
    derivatives = np.zeros_like(values)
    # The first endpoint index belongs to k and the second to a.
    psi = np.zeros((2, 2, len(x)))
    for l in range(1, 2*m+1):
        derivative = x*derivative + l*r*current
        prev, current = current, ((2*l-1)*x*current - (l-1)*prev)/l
        if l % 2:
            continue
        i = l//2
        derivatives += a[:, i-1, None]*derivative
        # Terms of the expanded determinant with j < i.
        psi += (values*u[i])[:, None, :]*a[None, :, i-1, None]
        if i < m:
            # Terms with j = i and all derivative indices at most j.
            psi -= (derivatives*v[i]/l)[None, :, :]*w[:, None, i, None]
            values += w[:, i, None]*current
            H += h[:, i, None]*current
    correction = np.sum(np.cumsum(w, axis=1)[:, None, :]*a, axis=2)
    psi -= correction[:, :, None]*current
    return derivatives[:, k//2::k], H, psi


def mesh():
    """Rational check with six intervals per row of the table in Section 4."""
    def root(x):
        return Q(1 + isqrt(int(10**6*x)), 1000)

    knots = [Q(i, 100) for i in (0, 1, 10, 25, 50, 75, 100)]
    rows = [(400, (68, 12, 11, 570, 16, 44, 11, 2, 22, 11)),
            (10000, (52, 5, 7, 1000, 19, 31, 19, 19, 31, 30))]
    for m, row in rows:
        A, T, d, L, t, Z, E, tp, Zp, dp = (Q(i, 100) for i in row)
        assert 1 - tp - Q(3, 2)*Zp - dp > 0
        lower = []
        for a, b in zip(knots, knots[1:]):
            P = min(1, root(1/(3*m*a))) if a else 1
            V = 1 - d - t - Z*root(2*b)
            if a:
                V = max(V, 1-d-Z*root(1/(3*a)))
            beta = min(A, T+b*A)
            F = 1-beta
            R = E+T+(1+t)*beta+b*A*L
            assert V > 0 and F > 0 and V*F > P*R
            lower.append(V*F-P*R)
        print("PASS", m, "minimum rational margin", min(lower))


def compare():
    maximum = np.zeros(3)
    count = 0
    for m in range(2, 400):
        k, t = finite.params(m)
        bound = finite.cap(m)
        coeff, _ = finite.data(m)
        for step in range(t):
            ends = [coeff(bound*j/t) for j in (step, step+1)]
            old = finite.eval_pair(m, k, ends)
            new = independent(m, k, ends)
            for i, (f, g) in enumerate(zip(old, new)):
                assert f.shape == g.shape
                err = np.max(abs(f-g))
                assert err < 1.e-7, (m, step, i, err)
                maximum[i] = max(maximum[i], err)
            count += 1
    print("PASS", count, "subintervals, maximum absolute differences", maximum)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for order in range(2, 9):
        symbolic(order)
    print("PASS symbolic checks for m = 2 through 8")
    mesh()
    compare()
