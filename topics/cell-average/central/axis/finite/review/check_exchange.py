"""Independent polynomial audit of the exchange determinant (SymPy 1.14.0)."""
from functools import cache
from math import comb
from sympy import Matrix, QQ, groebner, ones, ring, symbols

R, x, y = ring("x,y", QQ)


def swap(f):
    return f.compose([(x, y), (y, x)])


def lift(f):
    return f.compose([(x, x**2), (y, y**2)])


def C(i):
    return i * (2*i + 1)


def B(i):
    return (i + 1) * (2*i + 1)


def gram_kernel(m, z, gamma):
    # p(U,V) such that X p(X^2,Y^2) = gamma Q_z, via the original moments.
    # Start with all monomials in the odd-even block and solve their Gram system.
    mu = lambda a: QQ(1, 2*a+1) - 1/z
    exponents = [(i, d-i) for d in range(m) for i in range(d+1)]
    G = Matrix([[mu(i+k+1)*mu(j+l) for i, j in exponents] for k, l in exponents])
    coeff = G.inv(method="DM") * ones(len(exponents), 1)
    assert G * coeff == ones(len(exponents), 1)
    p = R.from_dict({ij: gamma * QQ.convert(c) for ij, c in zip(exponents, coeff)})
    kappa = gamma / sum(p.values())
    assert 0 < kappa < 1/z**2  # z lies below lambda
    return p, kappa


def deformation(p, z, kappa):
    # Apply tau to the squared-coordinate determinant for p, V p(V,U).
    # Contract each column separately for each product measure, including E x E.
    b = y*swap(p)
    out = R.zero
    for endpoint, weight in [(False, 1), (True, -kappa)]:
        mu = lambda a: QQ(1) if endpoint else QQ(1, 2*a+1) - 1/z

        @cache
        def col1(a):
            return sum((mu(i+1) * x**(a-i-1) for i in range(a)), R.zero)

        @cache
        def col2(h, d):
            return sum((mu(h+j) * y**(d-j-1) for j in range(d)), R.zero)

        for f, g, sign in [(p, b, 1), (b, p, -1)]:
            for (a, h), c in f.items():
                if a:
                    rest = sum((v * x**k * col2(h, d) for (k, d), v in g.items()), R.zero)
                    out += sign * weight * c * col1(a) * rest
    return out


@cache
def legendre(n):
    # Rodrigues in the original coordinate.
    return sum(QQ((-1)**k * comb(n, k) * comb(2*n-2*k, n), 2**n) * x**(n-2*k)
               for k in range(n//2+1))


def data(m, z, seed):
    # The second solution uses Z_0 = seed at the evaluation point, with
    # (1-X^2) Z_0' = 1. Compute the polynomial correction by uniform moments.
    W, c, T, L = [], [], [], []
    for i in range(m+1):
        P = legendre(2*i)
        den = z - B(i-1)
        w = P + (legendre(2*i-1).diff(x)/den if i else 0)
        tail = sum((v * QQ(1, a+1) * x**(k-a-1) for (k, _), v in P.items()
                    for a in range(0, k, 2)), R.zero)
        Z = seed*P - tail
        t = -(1-x**2)*Z.diff(x) - P
        ell = (x*t - (z-C(i))*(1-x**2)*Z) / den
        assert w*t-P.diff(x)*ell == -R.one*(z-C(i))/den
        W.append(w)
        c.append(P.diff(x))
        T.append(t)
        L.append(ell)
    return W, c, T, L


def check(m, delta):
    z = C(m) + delta
    gamma = delta * (z-1)/z**2
    p, kappa = gram_kernel(m, z, gamma)
    q = x*lift(p)
    diff = x*q - y*swap(q)
    endpoint_y = q.subs(x, 1) - y*swap(q).subs(x, 1)
    scale = (1-x**2)*(1-y**2)
    D = deformation(p, z, kappa)
    basis = groebner([p.as_expr(), swap(p).as_expr()], *symbols("x y"),
                     order="grevlex", domain=QQ)

    def zero_mod(f):
        # Split by parity before reducing in the squared variables.
        for a in range(2):
            for b in range(2):
                block = R.from_dict({(i//2, j//2): c for (i, j), c in f.items()
                                     if i%2 == a and j%2 == b})
                if block:
                    assert basis.reduce(block.as_expr())[1] == 0

    zero_mod(lift(D-swap(D)))
    allidx, inner = range(m+1), range(1, m)
    h = [(4*i+1)*z/(z-B(i)) for i in allidx]
    g = [2*i*(z-B(i))/((4*i+1)*(z-C(i))) for i in allidx]
    a = [gamma*z*h[m-i]/(z-C(i)) for i in allidx]
    r = [gamma*h[i]*h[m-i]*(g[i]-g[m-i]) for i in allidx]
    alpha = [(2*m+delta)/(z-B(i-1)) for i in allidx]
    assert r[0] == -2*m and r[m] == 2*m and a[m] == 1
    assert all(r[i] < 0 for i in inner if 2*i > m)
    # The imaginary coefficient i*pi/2 can be replaced by a formal scalar.
    w = QQ(2, 3)
    W, c, _, L = data(m, z, QQ(-3, 5))
    Y, cy, ty, ly = [[swap(f) for f in row] for row in data(m, z, QQ(5, 7)-w)]
    U = [ty[i]+1-C(i)/z for i in allidx]
    omega = lambda i, l: L[i]*W[l]-L[l]*W[i]
    assert q == sum(a[i]*c[i]*Y[m-i] for i in allidx)
    assert x*q == gamma * sum(h[i]*h[j]*W[i]*Y[j]*(1 if i+j < m else g[i])
                             for i in allidx for j in range(m+1-i))
    assert diff == sum(r[i]*W[i]*Y[m-i] for i in allidx)
    S = sum(omega(i, l)*(r[i]*a[m-l]*Y[m-i]*ty[m-l]-r[l]*a[m-i]*cy[m-i]*ly[m-l])
            for i in allidx for l in range(i))
    zero_mod(S-x*scale*lift(D))

    # Form x H F without dividing by x or H. The unmodified expressions are
    # also used below to test an exact polynomial identity away from the zeros.
    A0 = 2*m*L[m]+sum(r[i]*L[i]*Y[m-i] for i in inner)
    H = 2*m+sum(r[i]*alpha[i]*Y[m-i] for i in inner)
    HB = H*U[m]+sum(a[m-i]*(H*W[i]-alpha[i]*diff)*U[m-i] for i in inner)
    xE = 2*m*delta/(2*m+delta)*L[0]*(1-Y[m]/sum(W[m].values()))-gamma*x*endpoint_y
    xJ = 2*m*sum(a[m-i]*L[i]*(cy[m-i]*ly[m]-U[m-i]*Y[m]) for i in inner)
    xK = sum(r[i]*a[m-l]*omega(i, l)*(cy[m-l]*ly[m-i]-U[m-l]*Y[m-i])
             for i in inner for l in range(i+1, m))
    xHF = (A0+w*x*(1-x**2)*q)*HB+H*(xE+xJ+xK)
    b = sum(a[m-i]*alpha[i]*U[m-i] for i in inner)
    d = L[0]*U[m]+sum(a[m-i]*L[i]*U[m-i] for i in inner)-gamma*x
    assert xHF-H*S == (diff*(H*d-A0*b)+2*m*H*L[0]*swap(q)*ly[m]
                       + w*x*(1-x**2)*q*HB)
    zero_mod(xHF-x*H*scale*lift(D))
    print("PASS Gram kernel, exchange, determinant, extension and swap", m, delta)


def coefficients():
    # Check the full sign expansion by clearing the denominators.
    _, i, j, d = ring("i,j,d", QQ)
    z = C(i+j) + d
    numerator = (i*(z-B(i))*(4*j+1)*(z-C(j))
                 -j*(z-B(j))*(4*i+1)*(z-C(i)))
    expansion = (d**2+d*(2*i**2+2*j**2-i-j-1)
                 -8*i*j*(i**2+j**2)-28*i**2*j**2-4*(i**3+j**3)
                 -22*i*j*(i+j)-4*(i**2+j**2)-11*i*j-i-j)
    assert numerator == (i-j)*expansion
    # Check where the original rational spot checks lie relative to lambda.
    def ratio(m):
        z = C(m) + QQ(11, 4)
        return sum((4*i-1)*z*B(m-i)/((z-C(i))*(z-C(i-1))*(z-B(m-i)))
                   for i in range(1, m+1))
    assert all(ratio(k) < 1 for k in range(2, 9))
    assert all(ratio(k) > 1 for k in range(9, 14))
    print("PASS sign expansion and parameter audit")


def denominator():
    # Sum the two orientations separately after cancelling the factor g_j-g_i.
    def total(m):
        M = C(m)
        acc = QQ(0)
        for i in range(1, m):
            j = m-i
            difference = abs(QQ(2*j*(4*i+1), M-C(j))/(M-B(i))
                             - QQ(2*i*(4*j+1), M-C(i))/(M-B(j)))
            acc += difference * QQ(4*(M+3)*(2*m+4)*M, (2*i+1)*(2*j+1)*(m+i)*(m+j))
        return acc
    assert max((total(m), m) for m in range(4, 150)) == (QQ(432671503, 71424990), 5)
    print("PASS denominator 4 through 149")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    coefficients()
    denominator()
    for m in range(2, 9):
        check(m, QQ(1, 2))
