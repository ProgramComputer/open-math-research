"""Audit constants and algebraic identities in unequal.md (standard library)."""
from fractions import Fraction as Q
from check_tail import poly, derivative, lower_root, upper_root


def constants():
    # Coarser pi and log(2) bounds than the rational enclosures in check_tail.
    lo, hi = Q("3.1415"), Q("3.1416")
    log2 = Q(".694")
    n, a, A = Q(10**10), Q(1, 4), Q(512)
    M = n*(2*n+1)
    den = lo*lower_root(n*a)

    def test(name, t, bound):
        assert isinstance(t, Q) and t < Q(bound), (name, t, bound)
        print("PASS", name, format(float(t), ".9g"), "<", bound)

    test("A", Q("3.01")*Q("2.5"), "7.6")
    test("sum A sqrt(i/j)", Q("3.01")*(hi+Q("1.251")*(3*upper_root(2/n)+2*hi/n)), "9.6")
    test("endpoint y", Q("1.5")*(1+1/n)*Q("9.6")/lower_root(lo*n), ".01")
    test("endpoint corner", 3+9/M, "3.01")
    test("a squared lower bound", a*a, Q(".99")/(3*Q("3.01")))
    test("small h", 4+Q("1.5")/(a*lower_root(lo*a)), "12")
    test("large h", Q("2.5")+upper_root(3/lo), "4")
    test("B", Q("9.6")*(4+Q("6.02")*A/n), "39")
    test("x loss", 39/lower_root(lo*n)+3/(M*lower_root(lo*a)), ".01")
    test("odd derivative large", upper_root(hi*Q("1.5")*(1+Q(1, 3)+Q(1, 8))), "6")
    test("odd derivative small", 8*upper_root(hi), "15")
    test("kernel multiplier", 2+1/n, "2.01")
    test("endpoint primitive", Q("2.01")*(15+1+3), "40")
    test("Abel cost", 180*hi+120, "1000")
    test("c increment", Q("4.25")/lower_root(lo), "2.5")
    test("U increment", Q("4.25")*upper_root(hi)/2+16, "20")
    test("first f difference", Q("2.5")+12/(a*lower_root(lo)), "80")
    test("second f difference", 120/lower_root(lo), "80")
    test("c_m control", 10**5/Q(".99"), "110000")
    test("N coefficient", 1+Q("4.25")/4, "2.1")
    test("weighted sum", Q("3.8")*4*upper_root(Q("4.01")*Q("2.5")), "50")
    test("c_m term", 50*110000/(n*lower_root(a)), ".002")
    test("constant term", Q("7.6")*(12+2*(1+9*log2)), "210")
    test("variation maximum", Q("7.6")*Q("1.2"), "10")
    test("variation sum", Q(120*24+4000), "7000")
    test("y loss", Q(".003")+210/lower_root(lo*n)+7000*A/(n*lower_root(lo)), ".02")
    test("regular remainder", 2*39*Q("2.1")*Q("2.5")*Q("9.6")/den, ".026")
    test("k >= j", 150*Q("15.2")**2/den, ".221")
    test("two partial sums", (1+2/lo)*upper_root(hi), "4")
    test("k < j", 2*10**7/(lo*n*lower_root(a)), ".002")
    assert 8*n < 2**37
    test("k = m", 156*(2+2*(37*log2+8)/lo)/(n*lower_root(lo*n)), ".001")
    test("endpoint", 18/den, ".001")
    test("total", sum(map(Q, [".026", ".221", ".002", ".001", ".001"])), ".26")


def transfers(m, x):
    # An arbitrary seed replaces Z_0(x) at evaluation, with u^2 Z_0'(x) = 1.
    val = lambda f: sum(c*x**i for i, c in enumerate(f))
    C = lambda i: i*(2*i+1)
    B = lambda j: (j+1)*(2*j+1)
    z = C(m) + Q(1, 2)
    ga = (z-C(m))*(z-1)/z**2
    u2 = 1-x*x
    P, Z, T = [], [], []
    for n in range(2*m+2):
        p = poly(n)
        q = [Q(0)]*(n+1)
        for i, c in enumerate(p):
            for l in range(0, i, 2):
                q[i-l-1] += c/(l+1)
        P.append(val(p))
        seed = Q(5, 8)
        Z.append(seed*P[n] - val(q))
        T.append(u2*(val(derivative(q))-seed*val(derivative(p)))-P[n])
    W = [P[2*i]+(val(derivative(poly(2*i-1)))/(z-B(i-1)) if i else 0) for i in range(m)]
    L = [(x*T[2*i]-(z-C(i))*u2*Z[2*i])/(z-B(i-1)) for i in range(m)]
    U = [T[2*i]+1-C(i)/z for i in range(m+1)]
    c = [val(derivative(poly(2*i))) for i in range(m+1)]
    h = [(4*j+1)*z/(z-B(j)) for j in range(m)]
    for j in range(m):
        assert sum(h[i]*L[i] for i in range(j+1)) == z/(z-B(j))*(T[2*j+1]+x*(1-B(j)/z))
        assert sum(h[i]*W[i] for i in range(j+1)) == z/(z-B(j))*val(derivative(poly(2*j+1)))
    for k in range(1, m):
        l = m-k
        d = z-B(l-1)
        V = W[l]-x*c[m]/d
        N = L[l]-x*T[2*m]/d
        assert V*d == ((z-C(m))*P[2*l]+sum((4*i-1)*(P[2*l]-x*P[2*i-1]) for i in range(l+1, m+1)))
        assert N*d == x*u2*sum((4*i-1)*Z[2*i-1] for i in range(l+1, m+1))-(z-C(l))*u2*Z[2*l]
        assert U[k]-U[k-1] == -(4*k-1)*(u2*Z[2*k-1]+1/z)
        assert T[2*k] == Q(2*k*(2*k+1), 4*k+1)*(Z[2*k+1]-Z[2*k-1])
    # Verify the partial sum indices on a nonsymmetric input.
    f = [Q(i**3, m+i) for i in range(m)]
    g = [ga*z*f[i]/(z-C(i)) for i in range(m)]
    for G in (L, W):
        primitive = [sum(h[l]*G[l] for l in range(j+1)) for j in range(m)]
        for r in range(1, m):
            direct = sum(g[i]*h[m-i]*G[m-i] for i in range(1, r+1))
            diff = sum((g[i]-g[i-1])*primitive[m-i] for i in range(1, r+1))
            assert direct == diff-g[r]*primitive[m-r-1]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    constants()
    for m in range(2, 12):
        for x in (Q(0), Q(3, 5), Q(9999, 10000)):
            transfers(m, x)
    print("PASS 30 exact transfer cases")
