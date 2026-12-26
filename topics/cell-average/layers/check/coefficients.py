"""Independent integer interpolation of the scalar checks. No third-party imports."""
from math import comb, factorial
from itertools import product


def power_coeffs(values):
    # Newton expansion, divided differences at 0, 1, ..., degree.
    # Every intermediate is an integer for polynomials in Z[X].
    work = list(values)
    ans = [0] * len(work)
    term = [1]
    for k in range(len(work)):
        c, remainder = divmod(work[0], factorial(k))
        assert remainder == 0
        if c:
            for i, a in enumerate(term):
                ans[i] += c * a
        term = [a-k*b for a,b in zip([0]+term, term+[0])]
        work = [y-x for x,y in zip(work,work[1:])]
        if not any(work):
            break
    return ans


def interpolate(evaluator, degrees):
    # Rotate the first axis to the end after each interpolation.
    data = {point:evaluator(*point) for point in product(*(range(d+1) for d in degrees))}
    for d in degrees:
        out = {}
        for at in {p[1:] for p in data}:
            coef = power_coeffs(data.get((i,) + at, 0) for i in range(d+1))
            for k, c in enumerate(coef):
                if c:
                    out[at+(k,)] = c
        data = out
    return data


def triangular(i):
    return (i+1)*(i+2)//2


def spectral(x,y):
    i, j, m = x+1, y+1, x+y+2
    Z = 10*triangular(2*m-1)+31

    def term(i):
        # Unreduced ith summand in the spectral equation.
        q, r = 2*i-1, 2*(m-i)
        return ((2*q+1)*100*Z*triangular(r),
                (Z-10*triangular(q))*(Z-10*triangular(q-2))*(Z-10*triangular(r)))

    def barrier(a):
        b = m-1-a
        # Rows are homogeneous parts, with powers of a increasing from zero.
        table = [[3691], [-608464,559272], [-151951,41687,56927],
                 [65159,37816,43375,-9410], [253,22119,25027,7016,-214]]
        value = sum(v * a**j * b**(d-j) for d,row in enumerate(table) for j,v in enumerate(row))
        C = (2*a+2)*(2*b+3)
        return a*10000*(m-1)**3*C + a*b*value, C

    an, ad = barrier(i)
    bn, bd = barrier(i-1)
    pn, pd = term(i)
    fn, fd = term(m)
    assert 0 < fn < fd
    # Clear the forward difference minus term(i)/(1-term(m)).
    return m**20*((an*bd-bn*ad)*pd*(fd-fn) - pn*fd*ad*bd*10000*(m-1)**4)


def fold(x,y,u):
    # Carry numerator and denominator without cancellation.
    a, k = x+1, y+2
    m = a+k
    n = 2*m-1
    b = n-a
    z = (10+10*u)*triangular(n)+31+10*u

    def H(i):
        return z-(10+10*u)*triangular(i)

    def one_minus(a,b):
        assert b>a>0
        return b-a,b

    def product2(*terms):
        top = bot = 1
        for a,b in terms:
            assert a>0 and b>0
            top *= a
            bot *= b
        return top,bot

    def inv(fr):
        return fr[1],fr[0]

    def dF(i):
        j = n-i
        return one_minus(*product2((2*i+3,2*i+2), (2*j,2*j+1),
                                   (H(i),H(i+1)), (H(j),H(j-1))))

    def dV(i):
        j = n-i
        return one_minus(*product2((2*i+4,2*i+3), (2*j+1,2*j+2),
                                   (H(i-1),H(i)), (H(j-1),H(j-2))))

    def piL2_high(i):
        return 4,4*i+1

    def piL2_low(i):
        assert i>=4
        return 64,64*i+17

    def highGQ(i):
        return product2((2*i+1,1),(2*i+1,2*i+2),piL2_high(i),(H(i-1),H(i)))

    # Bound V_0/pi, then m V_0 g_a / (g_0 b_a).
    highV0 = product2((4*(n+1),(2*n+1)**2), (H(0)*H(n),z*H(n-1)), inv(piL2_low(n)))
    L = product2((m,1), highV0, inv(dF(0)), highGQ(a), highGQ(b),
                 dF(a), inv(dV(a)), (50,157))
    # Lower bound for the squared ratio V_{2a+1}/V_0.
    w = 2*a+1
    rn,rd = product2(((z*H(n-1))**2, (2*H(w-1)*H(n-w-1))**2),
                     piL2_low(n+1), inv(piL2_high(w+1)),inv(piL2_high(n-w+1)),(157,50))
    # Subtract the lower bound 2*r*w/(w+r^2) with r=12/25.
    below = one_minus(2*12*25*rn, 25**2*rn + 12**2*rd)
    ln, ld = product2(L,below)
    # Test 2 + 5/3 (1/a - 1/k) - 1/(3(m+5)) - ln/ld.
    M = m+5
    return (2*ld-ln)*3*a*k*M + ld*(5*(k-a)*M-a*k)


def change(coeffs,alpha,beta):
    # Substitute (X+alpha*Y, beta*X+Y).
    new = {}
    for (i,j),c in coeffs.items():
        for a in range(i+1 if alpha else 1):
            scalar = c*comb(i,a)*alpha**a
            for b in range(j+1 if beta else 1):
                p = (i-a+b,j+a-b)
                new[p] = new.get(p,0) + scalar*comb(j,b)*beta**b
    return {p:c for p,c in new.items() if c}


def sign_check(label, poly):
    assert poly.get((0,0),0)>0 and min(poly.values())>0
    print(label, 'PASS', len(poly), 'positive coefficients, total degree', max(map(sum,poly)))


if __name__ == '__main__':
    # The mth denominator has degree 3 because H(n)=31 and H(n-2) is affine.
    # Other denominators have degree 6. The barrier numerator has degree <=6.
    # Including C and m^20 gives <=6+2+6+3+20=37 in each coordinate.
    sign_check('Spectral', interpolate(spectral,(37,37)))
    # Upper degrees in (x,y) jointly and u separately. Every H,z has (2,1).
    # Each side of L has at most (31,10). The square-root correction has
    # at most (10,4). Clearing the final comparison costs (3,0).
    coeffs = interpolate(fold,(44,44,14))
    assert all(c>0 for (i,j,l),c in coeffs.items() if l>0)
    assert all(i+j<=44 for i,j,l in coeffs)
    p = {(i,j):c for (i,j,l),c in coeffs.items() if not l}
    print('u>0 powers PASS',len(coeffs)-len(p),'positive coefficients')
    print('Raw u^0 polynomial has',sum(c<0 for c in p.values()),'negative coefficients')
    for ab in [(1,0),(1,2),(0,2)]:
        sign_check(str(ab), change(p,*ab))
