"""Rational bounds for tail.md, plus exact moment checks of its new basis."""
from fractions import Fraction as Q
from math import comb, isqrt


def lower_root(t):
    """Round a nonnegative rational square root down to 15 decimal places."""
    t = Q(t)
    scale = 10**15
    return Q(isqrt(t.numerator * scale**2 // t.denominator), scale)


def upper_root(t):
    return lower_root(t) + Q(1, 10**15)


def constants():
    # Alternating series for Machin's identity and the positive power series
    # for log(2) = 2 atanh(1/3), with a geometric bound on the omitted tail.
    atan = lambda d, n: sum(Q((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(n))
    pi_lo = 16*atan(5, 10) - 4*atan(239, 5)
    pi_hi = 16*atan(5, 11) - 4*atan(239, 4)
    log2 = sum(Q(2, (2*k+1)*3**(2*k+1)) for k in range(12)) + Q(9, 4*3**25)
    assert Q('3.1415') < pi_lo < pi_hi < Q('3.1416')
    assert log2 < Q('.694')
    assert Q(1, 3)+Q(4, 9)*log2 < Q('.65')

    def below(label, value, limit):
        assert isinstance(value, Q) and value < Q(limit), (label, value, limit)
        # Only the printed estimate is rounded to nearest.
        print("PASS", label, format(float(value), '.10f'), "<", limit)

    m = Q(512)
    root = lower_root(pi_lo*m)
    below("nonlast scalar sum", (Q('.65')+(1+1/(2*m))*(1+9*log2)/m)/(1-1/(2*m)), "2/3")
    below("coefficient", 3*(1+1/(2*m)), "3.01")
    below("terminal shift", 3/(2*m**2*root), ".001")
    below("small h correction", Q('1.5')/(lower_root(pi_lo)*m**2), ".01")
    below("large h correction", Q('.36')*upper_root(2)+1/lower_root(pi_lo), "1.1")
    below("envelope", max(Q('4.01')*Q('.6'), 1+Q('1.1')/lower_root(Q('.6'))), "2.5")
    below("D multiplier", 1+1/m, "1.002")
    below("weight overhead", Q('1.25')+1/(2*m), "1.251")
    t1 = 3*upper_root(2/m)+2*pi_hi/m
    s = (pi_hi+Q('1.251')*Q('2.5')*t1
         +3/lower_root(m-1)+Q('1.1')*(3+9*log2)/lower_root(m))
    below("first part (5)", Q('3.01')*s, "13.10")

    def six(a, b):
        return 4*upper_root(Q(a)*Q(b)/m)+2*Q(b)/m

    below("weight in (7)", 1/(2*m), ".001")
    below("(7)", Q(2, 3)*(Q('1.001')*six('4.01', '2.5')+5*t1/(4*m)), ".381")
    below("second part (5)", Q('3.01')*Q('1.002')*Q('.381'), "1.16")
    below("B forward", Q('13.10')+Q('1.16'), "14.3")
    below("x loss", Q('14.3')/root+Q('.001'), ".36")
    below("odd wave coefficient squared", Q(18), Q('4.25')**2)
    below("derivative difference", Q('4.25')/4, "1.063")
    below("exception at j=1", 1/(m*(2*m+1)-1), ".001")
    below("transfer to m", 2+3/m, "2.01")
    below("minimum in (10)", Q('3.01')*Q('2.5')**2*six('1.1', '.51'), "2.54")
    below("last part in (10)", Q('3.01')*Q('2.01')*Q('.381')*(Q('14.3')/root+3/(2*m)), ".85")
    below("y loss", Q('.001')+(Q('13.10')+Q('2.54')+Q('.85'))/root, ".42")
    below("inner error", 2*Q('14.3')*(Q('13.10')+Q('1.16'))/(pi_lo*m), ".255")
    below("W endpoint", 1+1/(2*m), "1.001")
    below("endpoint sum / m", Q('3.01')*Q('2.5')*Q('1.001')*(1+Q(1, 4)+Q(1, 9)+Q(1, 3)), "13")
    below("last-row error", 3*13*Q('2.5')*(2+4/pi_lo)/(m*root), ".02")
    below("endpoint error", 18/(pi_lo*m), ".012")
    below("total error", Q('.255')+Q('.02')+Q('.012'), Q('.64')*Q('.58'))


def poly(n):
    # Rodrigues, ascending coefficients.
    f = [Q(0)]*(n+1)
    for k in range(n//2+1):
        f[n-2*k] = Q((-1)**k*comb(n, k)*comb(2*n-2*k, n), 2**n)
    return f


def derivative(f):
    return [i*c for i, c in enumerate(f) if i]


def multiply(f, g):
    h = [Q(0)]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i+j] += a*b
    return h


def moments(m, x):
    # Evaluate the polynomial divided differences directly by monomial
    # moments. The shifted second-solution seed is an arbitrary rational.
    C = lambda i: i*(2*i+1)
    z = C(m)+Q(1, 2)
    u2 = 1-x*x
    seed = Q(5, 7)
    G = u2*seed+x/z
    val = lambda f: sum(c*x**i for i, c in enumerate(f))
    div = [Q(0)]
    for i in range(4*m):
        div.append(x*div[-1]+(Q(1, i+1)-1/z if i%2 == 0 else 0))
    functional = lambda f: u2*sum(c*d for c, d in zip(f, div))-G*val(f)
    Z = [seed, x*seed-1]
    for n in range(1, 2*m):
        Z.append(((2*n+1)*x*Z[n]-n*Z[n-1])/(n+1))
    T = [Q(-1)]+[2*i*(x*Z[2*i]-Z[2*i-1]) for i in range(1, m+1)]
    L = [(x*T[j]-(z-C(j))*u2*Z[2*j])/(z-j*(2*j-1)) for j in range(m)]
    count = 0
    for k in range(1, m+1):
        c = derivative(poly(2*k))
        assert functional(c) == T[k]+1-C(k)/z
        for j in range(m):
            w = poly(2*j)
            if j:
                for i, v in enumerate(derivative(poly(2*j-1))):
                    w[i] += v/(z-j*(2*j-1))
            assert functional(w) == L[j]
            expected = T[k]*val(w)+(1-C(k)/z)*sum(w) if j <= k else val(c)*L[j]
            assert functional(multiply(c, w)) == expected
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    constants()
    n = sum(moments(m, x) for m in range(2, 10) for x in (Q(0), Q(3, 5), Q(13, 17)))
    print("PASS paired contractions", n)
