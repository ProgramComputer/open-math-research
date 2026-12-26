"""Independent exact checks for the unequal-weight determinant in near.md.

Use Python 3.10 or newer with assertions enabled. No proof scripts are imported.
All polynomials are sparse dictionaries in ordinary monomials X^i Y^j.
"""
from fractions import Fraction as F
from math import comb

X, Y = {(1, 0): F(1)}, {(0, 1): F(1)}


def combine(*terms):
    out = {}
    for scalar, poly in terms:
        for key, value in poly.items():
            out[key] = out.get(key, 0) + scalar * value
    return {key: value for key, value in out.items() if value}


def times(p, q):
    out = {}
    for (i, j), a in p.items():
        for (k, l), b in q.items():
            key = (i+k, j+l)
            out[key] = out.get(key, 0) + a*b
    return {key: value for key, value in out.items() if value}


def swap(p):
    return {(j, i): a for (i, j), a in p.items()}


def freeze(p, x):
    """Evaluate the first variable."""
    return combine(*((x**i, {(0, j): a}) for (i, j), a in p.items()))


def at(p, x, y=0):
    return sum(a*x**i*y**j for (i, j), a in p.items())


def divdiff(p, x):
    """Polynomial divided difference in the first variable."""
    return combine(*((x**(i-k-1), {(k, j): a}) for (i, j), a in p.items()
                     for k in range(i)))


def determinant(p, q, x, y):
    """Use the original two-column definition, with no denominator at a node."""
    def second(r):
        return swap(divdiff(swap(freeze(r, x)), y))
    return combine((1, times(divdiff(p, x), second(q))),
                   (-1, times(divdiff(q, x), second(p))))


def mixed(p, x, y):
    return swap(divdiff(swap(divdiff(p, x)), y))


def moment(p, a, b, i0=0, j0=0, *, product=True):
    """Integrate X^i0 Y^j0 p against the product measure or the cell residual."""
    constant = a*b if product else F(0)
    return sum(value * (F(1, (i+i0+1)*(j+j0+1))
                         - a/(j+j0+1) - b/(i+i0+1) + constant)
               for (i, j), value in p.items() if (i+i0) % 2 == (j+j0) % 2 == 0)


def endpoints(p):
    return sum(v for (i, j), v in p.items() if i % 2 == j % 2 == 0)


def legendre(n):
    return {(n-2*j, 0): F((-1)**j * comb(n, j)*comb(2*n-2*j, n), 2**n)
            for j in range(n//2+1)}


def derivative(p):
    return {(i-1, j): i*a for (i, j), a in p.items() if i}


def C(i):
    return i*(2*i+1)


def B(j):
    return (j+1)*(2*j+1)


def rows(m, z, r, s, sigma, top):
    """Equations of Section 2, including the exceptional column."""
    data = {(m, 0): top}
    for i in range(1, m):
        j = m-i
        alpha = sigma*(4*j+1)/((z-r*C(i))*(z-s*B(j-1)))
        data[i, j] = alpha
        for l in range(j+1, m):
            data[i, l] = -s*alpha*(4*l+1)/(z-s*B(j))
        data[i, m] = 2*m*s*alpha/(z-s*B(j))
        signed = sum(data[i, l] for l in range(j, m))
        assert signed == alpha*(z-s*B(m-1))/(z-s*B(j))
    return data


def functions(c, e, m, x, h, shift, initial):
    """Transfer formulas, checked entrywise by integrating monomials."""
    P = legendre(2*m)
    u2 = 1-x*x
    Z = [initial, x*initial-1]
    for n in range(1, 2*m):
        Z.append(((2*n+1)*x*Z[n]-n*Z[n-1])/(n+1))

    def T(n):
        return n*(x*Z[n]-Z[n-1])

    def shifted(p):
        return u2*moment(divdiff(p, x), h, F(0)) - (u2*Z[0]+x*h)*at(p, x)

    H = T(2*m) - (shift*u2*Z[2*m]/x if shift else 0)
    omega = 1 - h*(C(m)+shift)
    p, U, K, D = {}, {}, {}, {}
    M, N = C(m), B(m-1)
    assert at(e[m], 1) == F(N, 2*m)
    assert -at(P, x)*T(2*m)-u2*at(c[m], x)*Z[2*m] == 1
    assert 2*m*u2*Z[2*m]*at(e[m], x) + at(P, x)*T(2*m-1) == -x
    for j in range(m+1):
        K[j] = ((T(2*m-1)+x*(1-N*h))/(2*m) if j == m
                else -u2*Z[2*j]-x*h)
        assert K[j] == shifted(e[j])
        assert shifted(times(P, e[j])) == -u2*Z[2*m]*at(e[j], x)-x*h*at(e[j], 1)
    for i in range(1, m+1):
        g = c[i]
        if shift:
            g = combine((1, times(X, g)), (shift if i == m else F(0), P))
        factor = x if shift else F(1)
        p[i] = at(c[i], x)+(shift*at(P, x)/x if shift and i == m else 0)
        U[i] = H+omega if i == m else T(2*i)+1-C(i)*h
        assert p[i]*factor == at(g, x)
        assert U[i]*factor == shifted(g)
        for j in range(m+1):
            if i == m:
                q = H*at(e[j], x)+omega*at(e[j], 1)
            elif j == m:
                q = ((1-N*h)*C(i)+at(c[i], x)*T(2*m-1))/(2*m)
            elif j <= i:
                q = T(2*i)*at(e[j], x)+1-C(i)*h
            else:
                q = -u2*at(c[i], x)*Z[2*j]-C(i)*h
            D[i, j] = q
            assert factor*q == shifted(times(g, e[j]))
    assert M == at(c[m], 1)
    return p, U, K, D


def run(m, t, delta, x, y):
    M, N = C(m), B(m-1)
    z, d = M+delta, M+delta-t*M
    a, b = 1/z, t/z
    c = {i: derivative(legendre(2*i)) for i in range(1, m+1)}
    e = {j: legendre(2*j) for j in range(m)}
    e[m] = combine((F(1, 2*m), derivative(legendre(2*m-1))))
    P = legendre(2*m)

    def expand(array):
        return combine(*((w, times(c[i], swap(e[j]))) for (i, j), w in array.items()))

    sq = delta*(z-t)/t
    A = rows(m, z, 1, t, delta*(z-t), F(1))
    Q = expand(A)
    raw = rows(m, z, t, 1, t, t/(d*(z-1)))
    R = swap(expand(raw))  # alpha beta times the reverse reproducer
    for i in range(1, 2*m, 2):
        for j in range(0, 2*m-i, 2):
            assert moment(Q, a, b, i, j) == sq*a*b
            assert moment(R, a, b, j, i) == a*b

    gap = 1-at(R, 1, 1)
    assert gap > 0
    H = t*gap+t*z/(d*(z-1))
    L = d*gap/H
    assert d-t*L == t*z/((z-1)*H)
    E = rows(m, z, t, 1, t*z/H, F(1))
    G = swap(combine((1, times(X, expand(E))), (L, P)))
    aux = combine((1-b*N, P), (b, derivative(legendre(2*m-1))))
    assert G == combine((z*gap/H, swap(aux)), (z/H, times(Y, R)))
    for i in range(0, 2*m-1, 2):
        for j in range(0, 2*m-i-1, 2):
            assert moment(G, a, b, i, j, product=False) == 0

    # Test the actual path reversal before adjusting the node. The nonzero
    # residual away from the spectral root must be retained here.
    def residual(poly):
        return moment(poly, a, b, product=False)
    forward = determinant(Q, G, x, y)
    reverse = swap(determinant(swap(G), swap(Q), y, x))
    dxq, dxg = mixed(Q, x, y), mixed(G, x, y)
    assert combine((1, forward), (-1, reverse)) == combine(
        (1, times(dxq, G)), (-at(G, x, y), dxq),
        (-1, times(dxg, Q)), (at(Q, x, y), dxg))
    assert residual(forward)-residual(reverse) == (
        at(Q, x, y)*residual(dxg)-at(G, x, y)*residual(dxq)
        - a*b*(sq-at(Q, 1, 1))*endpoints(times(X, dxg)))

    # Force a common rational node. Leave both top rows and all exceptional
    # coefficients unchanged. Reproduction is no longer asserted.
    if x:
        A[1, 0] = -at(Q, x, y)/(3*x)
    E[1, 0] = -at(G, x, y)/(3*y*y)
    Q = expand(A)
    G = swap(combine((1, times(X, expand(E))), (L, P)))
    assert at(Q, x, y) == at(G, x, y) == 0
    data = ((Q, G, A, E, x, y, a, b, F(0), L),
            (swap(G), swap(Q), E, A, y, x, b, a, L, F(0)))
    for q, g, V, W, s, r, hs, hr, ls, lr in data:
        p, U, K, _ = functions(c, e, m, s, hs, ls, F(3, 13))
        p2, _, _, D = functions(c, e, m, r, hr, lr, F(-5, 17))
        S = {k: sum(v*at(e[l], s) for (i, l), v in W.items() if i == k)
             for k in range(1, m+1)}
        assert sum(S[k]*p2[k] for k in S) == 0
        assert sum(S[k]*D[k, m] for k in S) == (
            (1-hr*N)*(sum(S[k]*C(k) for k in S)+lr)/(2*m))
        total = sum(w1*w2*(U[i]*at(e[l], s)-p[i]*K[l])*D[k, j]
                    for (i, j), w1 in V.items() for (k, l), w2 in W.items())
        det = determinant(q, g, s, r)
        scale = (1-s*s)*(1-r*r)/y
        edge = (at(q, 1, 1)*at(g, s, 1)
                - (1 if ls else s)*at(g, 1, 1)*at(q, s, 1))
        assert total == scale*moment(det, hs, hr)
        assert edge == scale*endpoints(det)
        assert total-hs*hr*edge == scale*moment(det, hs, hr, product=False)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    count = 0
    for m in (2, 3, 4, 5, 7, 9):
        for t, x, y in ((F(2, 3), F(0), F(3, 7)),
                        (1-F(1, m+1), F(2, 5), F(4, 7)),
                        (1-F(1, (m+1)**2), F(11, 13), F(5, 17)),
                        (1-F(1, (m+1)**5), F(8, 9), F(1, 10**5))):
            run(m, t, F(15, 4), x, y)
            count += 1
    print(f"PASS {count} rational kernel and reversal checks, "
          f"{2*count} ordered determinant checks")
