"""Independent rank-inequality checks. Only the Python standard library is needed.

The principal verifications interpolate differently cleared integer polynomials.
No symbolic algebra, numerical root test or floating-point step is used.
"""
from fractions import Fraction as F
from math import comb, factorial


def coefficients(values):
    """Recover ascending coefficients of d! times f from f(0),...,f(d)."""
    d = len(values) - 1
    delta = []
    while values:
        delta.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    # Newton interpolation using falling factorials and one common denominator.
    result = []
    for k in range(d, -1, -1):
        nxt = [delta[k]*(factorial(d)//factorial(k))] + result
        for idx, c in enumerate(result):
            nxt[idx] -= k*c
        result = nxt
    return result


def certify(values, degree):
    """Interpolate first in y and then in x. Check both numerators."""
    for channel in (0, 1):
        data = [coefficients([pair[channel] for pair in row]) for row in values]
        table = [coefficients(list(col)) for col in zip(*data)]
        assert table[0][0] > 0
        assert all(v >= 0 and (i+j <= degree or v == 0)
                   for j, row in enumerate(table) for i, v in enumerate(row))


def regions(bound, degree, test):
    # Test every ordered pair of strips and the final quadrant. At index
    # 'bound' a variable is free. All indices below 'bound' are fixed.
    for p in range(1, bound+1):
        for q in range(1, bound+1):
            xs = range(degree+1) if p == bound else [0]
            ys = range(degree+1) if q == bound else [0]
            certify([[test(p+x, q+y) for y in ys] for x in xs], degree)


def even(i, j):
    m = i+j
    C = lambda k: (2*k+1)*(k+1)
    M = C(m)
    a, b = i*(i+1), j*(j+1)
    p, q = M-C(i), M-C(j)
    s, t = M-C(i-1), M-C(j-1)
    # D=N/H without gcd cancellations. The degrees of N and H are <=13,14.
    H = 8*m*m*a*b*p*q*s*t
    N = ((8*m-10)*a*b+9*m*(a+b))*p*q*s*t
    N -= 4*m*m*a*b*M*((4*i+1)*C(j)*t+(4*j+1)*C(i)*s)
    Utop = 408*(5*i+2)*(5*j+2)*(M-1)**2
    Ubottom = 500*(8*m+3)*(p*q)**2
    # U has numerator and denominator degrees <=6,9.
    return N, N*N*Ubottom-H*H*Utop


def scale(H, numerator, denominator):
    # Each positive denominator divides H as an integer polynomial.
    assert denominator > 0
    factor, rem = divmod(H, denominator)
    assert not rem
    return factor*numerator


def odd(i, j, mode):
    # N/H - (P/H) L_i L_j/L_m is the proposed positive difference.
    m = i+j
    C = lambda k: k*(2*k+1)
    B = lambda k: (k+1)*(2*k+1)
    M = C(m)
    Z = 2*M+5  # Z=2u
    gap = lambda k: Z-2*C(k)
    R = Z-2*B(m-1)
    base = lambda x, y: gap(x)*(M-B(y))
    joint = lambda x, y: base(x,y)*gap(x-1)
    b = [565,250,120,50,15] if mode == 0 else [585,93]
    budget = lambda x: b[x-1] if x <= len(b) else 0
    budget_num = (1000+budget(i)+budget(j))*(m-1)+1000-2*sum(b[:m-1])
    budget_den = 1000*m*(m-1)
    if mode == 0:
        H = budget_den*(M-1)*R*gap(m-1)*joint(i,j)*joint(j,i)
        N = scale(H, 2*budget_num, budget_den)
        N -= scale(H,4*Z*(2*m-1),(m-1)*(M-1)*R*gap(m-1))
        P = 0
        for x,y in [(i,j), (j,i)]:
            N -= scale(H, 2*Z*(4*x-1)*B(y), joint(x,y))
            eta4 = 1 if y == 1 and m >= 3 else 4
            P += scale(H, eta4*Z*x*(4*y+1), R*base(x,y))
    else:
        H = budget_den*base(i,j)*base(j,i)
        N = scale(H, 2*budget_num, budget_den)
        P = sum(scale(H, 5*x*(4*y+1)*(M-1), m*base(x,y))
                for x,y in [(i,j), (j,i)])
    # For mode 0, deg H<=20, deg N<=19 and deg P<=18.
    # For mode 1, deg H<=10, deg N<=9 and deg P<=9.
    Vtop = 25*(128*m+17)
    Vbottom = 314*(8*i+1)*(8*j+1)
    return N, N*N*Vbottom-P*P*Vtop


def c(k):
    return (k+1)*(k+2)//2


def side_identities():
    # Delta for (2i+c)*L_i^2 after removing positive factors.
    def wallis(i, c):
        return ((2*i+2+c)*(4*i+1)**2*(4*i+3)**2
                -(2*i+c)*(4*i+2)**2*(4*i+4)**2)
    # Degree <=5. Check the two formulas and signs by interpolation.
    for i in range(6):
        assert wallis(i,F(1,4)) == 8*i*i+10*i+F(17,4)
        assert wallis(i,F(17,64)) == -4*i**3+F(i*i+11*i,2)+F(217,64)
    assert max(coefficients([wallis(i+2,F(17,64)) for i in range(6)])) <= 0
    assert wallis(2,F(17,64)) < 0
    # The even Wallis comparison uses (2l+1)*binom(2l,l)/4^l.
    def change(i, c):
        return (2*i+3)**2*(i+c)-(2*i+2)**2*(i+1+c)
    assert max(coefficients([change(i,F(3,4)) for i in range(4)])) <= 0
    assert min(coefficients([change(i,F(4,5)) for i in range(4)])) >= 0
    # W_2/W_1 contains (21/16)*8i(2i+1)/((4i+1)(4i+3)).
    ratio = lambda i: 21*8*i*(2*i+1)-16*(4*i+1)*(4*i+3)
    assert min(coefficients([ratio(i+2) for i in range(3)])) > 0
    assert F(21*8*3,16*5*7) == F(9,10)
    assert F(9*11,10*18) > F(1,2)
    # Beta/alpha < 1, plus the bound on the top-form loss, for n>=4.
    for test in (lambda n: 2*(2*n-1)*(2*n-3)-5*n*(n-1),
                 lambda n: n*n*(2*n-3)-(n+1)*(n*n-n+3)):
        assert min(coefficients([test(n+4) for n in range(4)])) >= 0
        assert test(4) > 0
    # The next identities are polynomial after clearing denominators,
    # of degrees at most 5 for the loss and at most 3 for I_m-W_0.
    for n in range(4,10):
        alpha = F(n+1,2*n+1)
        beta = alpha*F(5*n*(n-1),2*(2*n-1)*(2*n-3))
        loss = beta*(c(n)-c(n-4))-alpha*(c(n)-c(n-2))
        assert loss == F((n+1)*(n*n-n+3),(2*n-3)*(2*n+1))
    for m in range(2,6):
        for u in (0,1):
            assert ((4*m-1)*(u-m*(2*m-1))-2*m*(u-(m-1)*(2*m-1))
                    == (2*m-1)*(u-m*(2*m+1)))


def endpoint_test():
    # Test the n=256 example with the unreduced even-even product sum.
    n = 256
    d = F(11,2)
    z = c(n)+d
    weight = [F(4*i+1)/((z-c(2*i))*(z-c(2*i-2))) for i in range(n//2+1)]
    total = z*z*sum(a*b for i,a in enumerate(weight) for b in weight[:len(weight)-i])
    K = F((2*n+1)*(2*n-1),n*(n-1))
    assert total > 1
    assert 3*n*d > 2*K*(z-c(n-2))


def leading_forms():
    # Independent finite conversion checks using univariate Gram elimination.
    # For mu_(1/u) use the monic polynomial projected off lower powers.
    # Save its value at 1, norm and leading coefficient in the endpoint
    # normalization. The product kernel is their tensor product by total degree.
    def data(n, u):
        mu = lambda k: F(0) if k%2 else F(1,k+1)-1/u
        polys, norms, weights, leads = [], [], [], []
        for k in range(n+1):
            p = [F(0)]*k+[F(1)]
            for q, norm in zip(polys,norms):
                factor = sum(v*mu(k+l) for l,v in enumerate(q))/norm
                for l,v in enumerate(q):
                    p[l] -= factor*v
            norm = sum(v*mu(k+l) for l,v in enumerate(p))
            polys.append(p)
            norms.append(norm)
            if k < n:
                weights.append(sum(p)**2/norm)
            leads.append(1/sum(p))
        return weights, leads
    L = lambda i: F(comb(4*i,2*i),16**i)
    for n in range(2,13):
        z = c(n)+F(17,6)
        t = F(5,8)
        m = (n+1)//2
        for u,v in [(z,z/t),(z/t,z),(z,z)]:
            A, p = data(n+1,u)
            B, q = data(n+1,v)
            for k in range(n%2,n+1,2):
                i,j = (k+1)//2,(n-k)//2
                term = A[k]*sum(B[:n-k+1:2])/(u*v)
                top = A[k]*B[n-k]*p[k]*q[n-k]/(u*v)
                assert term == ((2*k+1)*u*c(n-k)
                                /((u-c(k))*(u-c(k-2))*(v-c(n-k))))
                if n%2:
                    assert top/p[n+1] == (2*u*i*(4*j+1)*L(i)*L(j)
                                         /((u-c(n-1))*L(m)*(u-c(k))*(v-c(n-k))))
                else:
                    last = A[n]*B[0]*p[n]*q[0]/(u*v)
                    assert top/last == ((4*i+1)*(4*j+1)*L(i)*L(j)*(u-c(n))*(v-1)
                                        /((4*m+1)*L(m)*(u-c(k))*(v-c(n-k))))
                    if n >= 4:
                        beta = F(5*n*(n-1)*(n+1),2*(2*n-1)*(2*n-3)*(2*n+1))
                        assert p[n-2]*q[3]/q[n+1] == (beta*(1-c(1)/v)
                                                      *(1-c(n-4)/u)/(1-c(n-1)/v))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    side_identities()
    endpoint_test()
    leading_forms()
    print('PASS side identities, n=256 example and finite kernel conversions n=2..12')
    regions(2,35,even)
    print('PASS even, four ordered regions, total degree bound 35')
    regions(6,40,lambda i,j: odd(i,j,0))
    print('PASS odd G0, 36 ordered regions, total degree bound 40')
    regions(3,20,lambda i,j: odd(i,j,1))
    print('PASS odd G1, nine ordered regions, total degree bound 20')
