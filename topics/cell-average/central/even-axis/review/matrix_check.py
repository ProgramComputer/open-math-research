"""Exact rational tests of the determinant reduction. Requires Python 3 and SymPy."""
from sympy import Matrix, QQ
from sympy.polys.rings import ring

R, s, r = ring("s,r", QQ)
u2, v2 = 1 - s**2, 1 - r**2


def mean(j):
    return QQ(0) if j % 2 else QQ(1, j + 1)


def mu(h, j):
    return mean(j) - (0 if j % 2 else h)


def solve(A, b):
    return [QQ.convert(x) for x in Matrix(A).inv() * Matrix(b)]


def kernel(n, a, b, target):
    # Construct the scaled reproducer directly in the monomial basis.
    basis = [(i, j) for i in range(0, n + 1, 2) for j in range(0, n - i + 1, 2)]
    gram = [[mu(a, i+k)*mu(b, j+l) for k, l in basis] for i, j in basis]
    return R.from_dict(dict(zip(basis, solve(gram, [target] * len(basis)))))


def orthogonal(h, x, n):
    # Orthogonality to every lower monomial of the same parity, F(1) = 1.
    powers = list(range(n % 2, n + 1, 2))
    A = [[mu(h, i+j) for i in powers] for j in powers[:-1]]
    coeff = solve(A + [[1] * len(powers)], [0] * (len(powers)-1) + [1])
    return sum(c * x**i for c, i in zip(coeff, powers))


def raw(x, h, n):
    # (1-x^2) mu_h Delta_x evaluated on each monomial.
    return [(1-x**2)*sum((mu(h, j)*x**(i-j-1) for j in range(i)), R.zero)
            for i in range(n + 1)]


def apply(p, left, right):
    return sum((c*left[i]*right[j] for (i, j), c in p.items()), R.zero)


def determinant(Q, G, a, b):
    # Integrate with L = C - aX - bY. A term of
    # Delta_x(x^i y^j) Delta_y(x^k y^l) has x,y powers h,j+w.
    def product(P, T):
        result = R.zero
        for (i, j), p in P.items():
            for (k, l), q in T.items():
                for h in range(0, i, 2):
                    for w in range(j % 2, l, 2):
                        moment = mean(h)*mean(j+w) - a*mean(j+w) - b*mean(h)
                        key = i - h - 1 + k, l - w - 1
                        result[key] = result.get(key, QQ(0)) + p*q*moment
        return result
    return u2*v2*(product(Q, G) - product(G, Q))


def test_column(x, h, n, shift, column):
    # Substitute shift for Z_0(x) after differentiation.
    P = [R.one, x]
    Z = [R.one * shift, x * shift - 1]
    for j in range(1, n + 1):
        for row in (P, Z):
            row.append(((2*j + 1)*x*row[j] - j*row[j-1]) / (j + 1))
    for j in range(n + 2):
        assert column(P[j]) == -(1-x**2)*Z[j] - h*(1 if j % 2 else x)
    for j in range(0, n + 1, 2):
        c = (j+1)*(j+2)//2
        derivative = (j+1)*(Z[j] - x*Z[j+1])
        assert column(P[j+1].diff(x)) == -derivative + x*(1 - h*c)
    return P


def test_rows(n, z, t, delta, Q, P, T):
    # Compare both row expansions with the monomial Gram solution.
    m = n//2
    C = [(i+1)*(2*i+1) for i in range(m+1)]
    D = [P[2*i+1].diff(s) for i in range(m+1)]
    E = [T[2*i+1].diff(r) for i in range(m+1)]
    rho = delta*(z-t)/((z-1)*(z-t*C[m]))
    forward, backward = D[m], rho*E[m]
    correction = -delta*(z-t)/((z-1)*(z-t*C[m-1])) * E[m-1]
    for i in range(m):
        j = m-i
        num = delta*(z-t)*(4*j+1)
        a = num/((z-C[i])*(z-t*C[j-1]))
        b = num/((z-t*C[i])*(z-C[j-1]))
        row = a*D[i]*(T[2*j] + t*E[j]/(z-t*C[j]))
        if i == 0:
            assert row == rho*E[m] + correction
        forward += row
        backward += b*E[i]*(P[2*j] + D[j]/(z-C[j]))
    assert forward == Q == backward

def case(n, t, delta):
    z = delta + (n + 1)*(n + 2)//2
    a, b = 1/z, t/z
    target = delta*(z-t)/z**2
    Q = kernel(n, a, b, target)
    f0, f2 = (z*orthogonal(a, s, k) for k in (n, n-2))
    g, g3 = z*orthogonal(b, r, n+1), orthogonal(b, r, 3)
    h, zeta = 5*(1 - 3*b)/2, z - n*(n - 1)//2
    K = QQ((2*n + 1)*(2*n - 1), n*(n - 1))
    c = 1 - 2*h/(3*(1-b)) + h*r**2
    sx, ry = [s**i for i in range(n+2)], [r**i for i in range(n+2)]
    U0, V0 = raw(s, a, n+1), raw(r, b, n+1)
    cx, cy = QQ(-13, 7), QQ(9, 5)
    A, B = cx*u2 + a*s, cy*v2 + b*r
    U = [w - A*p for w, p in zip(U0, sx)]
    V = [w - B*p for w, p in zip(V0, ry)]

    def Xp(p):
        return apply(p, U, ry)

    def Yp(p):
        return apply(p, sx, V)

    def bracket(p, l):
        return Xp(p)*l - p*Xp(l)

    P = test_column(s, a, n, cx, Xp)
    T = test_column(r, b, n, cy, Yp)
    D, D2 = P[n+1].diff(s), P[n-1].diff(s)
    assert f0 == D + delta*P[n] and f2 == D2 + zeta*P[n-2]
    assert g == t*r*T[n+1].diff(r) + (z - t*(z-delta))*T[n+1]
    assert g3 == h*r**3 + (1-h)*r
    test_rows(n, z, t, delta, Q, P, T)
    d = z - t*(z-delta)
    Dr = T[n+1].diff(r)
    assert Dr*Yp(g) - g*Yp(Dr) == d*(1 - r*g/z)
    assert apply(Q, sx, [mu(b, i) for i in range(n+1)]) == (1-b)*D
    y2Q = apply(Q, sx, [mu(b, i+2) for i in range(n+1)])
    assert y2Q == (1-b)*D - QQ(2, 3)*(D - delta/zeta*D2)
    assert bracket(f0, D) == delta*s*(1 - f0/z)
    assert bracket(f2, D2) == zeta*s*(1 - f2/z)
    assert bracket(f2, D) == delta*s*(1 - f2/z) - zeta*K*s*u2

    # M10/v^2 and M01/u^2 are polynomials by construction.
    m10, m01, m11 = Xp(Q), Yp(Q), apply(Q, U, V)
    Qs1 = Q.subs(r, 1)
    Q11 = Qs1.subs(s, 1)
    # Both sides are affine in e, so two distinct values suffice.
    for e in (QQ(0), QQ(1, 2*n)):
        fbar = (1-e)*f0 + e*f2
        f = (1-e)*f0 + e*g3.exquo(r)*f2
        G = g - r*f
        linear = Yp(g)*m10 - g*m11 + r*Xp(f)*m01
        E = (1-b)*s*(-delta*r**2*(1-fbar/z)
                     + e*h*delta*r**2*v2*(1-f2/z) - e*c*zeta*K*u2*v2)
        # Explicit multiples of the two common-zero equations and
        # the secular equation. See README.md for the derivation.
        DQ = (A*apply(g, sx, V0) + B*r*Xp(f)
              - (1-e)*apply(f0, U0, ry)*apply(r, sx, V0)
              - e*apply(f2, U0, ry)*apply(g3, sx, V0) + a*b*s*G.subs(r, 1))
        DG = -A*apply(Q, sx, V0) + a*b*s*r*(Q11 - Qs1)
        diff = determinant(Q, G, a, b) - linear - E
        assert diff == Q*DQ + G*DG + s*G.subs(r, 1)*(target - a*b*Q11)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    params = [(QQ(1), QQ(11, 2)), (QQ(1, 3), QQ(2, 3)),
              (QQ(1, 10**7), QQ(1, 10**7)), (1 - QQ(1, 10**7), QQ(17, 3))]
    for n in range(4, 13, 2):
        for t, delta in params:
            case(n, t, delta)
    print("PASS 20 moment systems and 40 bivariate polynomial identities")
