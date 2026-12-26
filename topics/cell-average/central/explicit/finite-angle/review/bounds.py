"""Rational cross-checks of the constants in the even certificate. Optional complete logs."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")


def trig_lower(x):
    return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(8))


def exp_bounds(x):
    # Positive terms. Bound the remainder by the first omitted term and
    # a geometric series with the next ratio.
    assert 0 <= x < 120
    term = total = Q(1)
    for i in range(1, 121):
        term *= x/i
        total += term
    return total, total+term*x/(121-x)


pi = Q(355, 113)  # upper bound
assert (pi/2)**32/factorial(32) < Q(1, 10**26)
assert exp_bounds(Q(18))[1]*18**111/factorial(111) < Q(1, 10**24)
for ell in range(10, 17):
    _, b = exp_bounds(Q(26, 10*ell))
    assert ell*(b-1/b)/4 < Q("1.32")
assert trig_lower(Q("1.32")) > Q(".24")
b = exp_bounds(Q("1.9"))[1]
assert (1+(b+1/b)/2)/24 < Q(".2")
for d, sigma in [(21*16, Q(26,160)), (29, Q("1.9"))]:
    assert exp_bounds(sigma*d)[0]*(exp_bounds(sigma)[0]-1) > 2*10**21
c = 1/trig_lower(5*pi/14)
b = 1-1/c**2
assert c*(c-1-b/2)/b**2 < Q("3.15")
assert pi/(96*Q(".108")) < Q(".304")
assert trig_lower(Q(".304"))**2 > Q(".91") > Q(19,21)
assert Q("1.259")**3 < 2 and Q("2.802")**3 < 22
assert Q(".123")**2*(Q("1.259")+Q("2.802"))**3 > 1
assert Q(".123")**2*2*255**2*4 < 90**2


def spectral(m):
    # At t=1 use successive differences of the endpoint reproducer,
    # instead of the factored summands in the checker.
    c = [Q((2*i+1)*(i+1)) for i in range(m+1)]
    M = c[m]

    def sec(x):
        z = M+x
        row = [y/(z-y) for y in c]
        return row[0]*row[m]+sum((row[i]-row[i-1])*row[m-i] for i in range(1,m+1))

    assert sec(5) > 1 > sec(6)
    tenth = max(i for i in range(50,57) if sec(Q(i,10)) > 1)
    z = M+Q("4.9")
    row = [y/(M-y) for y in c[:-1]]
    bound = row[0]*M/(z-M)+sum((row[i]-row[i-1])*c[m-i]/(z-c[m-i])
                                for i in range(1,m))
    assert bound < Q(".865")
    return tenth, bound


def strips(m):
    N, M, K = 2*m+1, Q((2*m+1)*(m+1)), Q(4*m+1)
    # Endpoint restriction in the two spatial coordinates.
    assert Q(1)-Q(4,N**2) > (1-Q(2,N))**2
    assert M/(N**2*(2-Q(1,N**2))) < Q(".26")
    assert Q("1.82")**2 < 8*Q(".644")**2
    assert Q(".644")*M+11 < Q(".74")*M
    # The two branch contours.
    assert M+8 < 8*Q(".135")*(M+Q("3.9"))
    assert (1/(4*(M-2)) + Q(".865")*(M+Q("4.9"))/(4*M) *
            (1+1/M)*(K/(K-1))**2) < Q(".24")
    assert (K-1)*(M-Q(".2"))*Q(".76") > K*(M+1)/5
    large = Q("1.02")
    assert (M+8)/M <= large and M*Q("4.9")/(M+Q("4.9")) > Q("4.8")
    assert (M+1)/(5*M) < Q(".21")
    assert (M-1)*Q(".8") > M*Q(".79") and (M+1)*Q("1.2") < M*Q("1.21")
    assert 1-Q(".21")**2/Q(".395")**2 > Q(".24")*(1+Q(".21")**2/Q(".395")**2)
    assert (M/2-1)/N**2 >= max(Q(4,N), Q(1,5))
    assert M*Q(".79") > 2*K*Q(".21")
    # Gap for z-t*C_i in the small chart and z-C_i in either chart.
    assert K-1 > K*Q(".98") and M-1 > M*Q(".98")
    assert 8*(M+8+large)*5/(2*(Q(".98")*N)**2) < 30
    assert Q(1,2) + large/(Q(".98")*K) < 1
    assert Q(1,2) + 2/(Q(".98")*N) < 1
    assert 5*N*N < 4*10**5 and 32+2*N < 600
    # Uniform coefficient bounds, using abs(t/z) <= 1/M and abs(z)>=M-1.
    rho_d = 8*(M+8+large)/(M-2)
    coef = Q("1.5")*rho_d*(1+1/(M-1))/(1-6/M)
    assert rho_d < 9 and coef < 13
    assert Q(3,2)*6*(M+7)/(M-1)*(1+1/M)/(1-6/M) < 10
    assert coef*(Q("1.5")+Q("7.5")/M) < 21
    assert Q(2,3)+Q(10,3)/(M-1) < 1
    assert 1+coef*Q("2.5")*(1+3/M)/(4*(K-1)) < Q("1.14")
    assert Q("1.14")*(1+Q(8,N))+Q(21,N)*N/K < 2
    assert Q("1.14")*8+21 < 32
    assert (1+1/M)*(8+14)+9 < 40
    assert 40*5*(4*M+32+N*Q("1.21")*M)/(Q("4.8")*(Q("4.8")-large)) < 10**9
    assert 127*30*(4*10**5+2*M*25+600*25+M) < 10**10
    # Spatial endpoint-sector bounds.
    assert 4*(1+Q(N*N,24)) < Q(N*N,4)
    assert Q(N*N,25)+Q(1,N*N) < Q(N*N,16)
    assert 2/trig_lower(pi/48)**2 < Q(N,2)
    # Compare the exact sector speeds with the integer subdivision rule.
    sizes = [1, 1]
    for v in [0, 1]:
        for j in range(24):
            d = min(j,23-j)
            k = 2*N+18
            if d:
                top = k+(1+v)*Q(24,d)
                speed = k+(1+v)*((24+d-1)//d)
            else:
                top = k+Q(N,2)+v*(2*N if j == 0 else Q(N,2))
                speed = k+(N+1)//2+v*(2*N if j == 0 else 2*((N+3)//4))
            count = (108*speed + 999)//1000
            assert pi*top/(96*count) < Q(".304")
            sizes[v] += count
    return sizes


def logs(file, sizes, levels):
    lines = file.read_text().splitlines()
    assert len(lines) == 2*len(levels)
    least, points = [Q(1), Q(1)], 0
    for i, line in enumerate(lines):
        idx, chart = divmod(i, 2)
        m = 16+idx
        a, b, *rest = line.split()
        row = dict(field.split('=') for field in rest)
        assert a == f"m={m}" and b == "LS"[chart]
        assert row["q"] == f"{levels[idx][0]}/10"
        p, q = sizes[idx]
        assert row["spatial"] == f"{p}x{q}"
        slices = int(row["slices"])
        if chart:
            assert slices == 43
        else:
            ell, rem = divmod(slices-1, 30)
            assert rem == 0 and 10 <= ell <= 16
            assert exp_bounds(Q(ell))[0] > 110*(m+1)*(2*m+1)
        points += p*q*slices
        # Enlarge %.3g by 0.6%, and %.7f by one full last place.
        lo = Q(row["low"])-Q("1e-7")
        hi = Q(row["high"])+Q("1e-7")
        tail = Q(row["fourth"])*Q("1.006")
        err = Q(row["err"])*Q("1.006")
        assert 0 < lo < hi < 10 and 0 < err < Q(".001") and 0 < tail
        cost = Q("3.15")*tail + 6*(err+Q("1e-5"))
        slack = lo-cost-(hi+cost)/20
        assert slack > Q(".0001")
        least[chart] = min(least[chart], slack)
    print("PASS", points, "sample points, conservative printed margins", *map(float,least))


sizes = [strips(m) for m in range(16,128)]
levels = [spectral(m) for m in range(16,128)]
print("PASS", len(levels), "orders, max S", float(max(b for a,b in levels)))
for name in sys.argv[1:]:
    logs(Path(name), sizes, levels)
