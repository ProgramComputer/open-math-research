"""Check the order lists, sample counts, complex margins and interpolation constants."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Use enabled assertions")


def lower_exp(x):
    return sum(Q(x)**i/factorial(i) for i in range(120))


def check_constants():
    # Subtracting an upper bound for cos from one gives a lower bound on sin².
    for a, cap in [(Q(1, 4), Q(93, 100)), (Q(5, 14), Q(315, 100))]:
        x = a*Q(355, 113)
        co = sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(12))
        c, b = 1/co, 1-co**2
        assert 0 < co < 1 and c*(c-1-b/2)/b**2 < cap
    for x, d, target in [(Q(1, 4), 108, Q(16, 10**6)), (Q(5, 2), 11, Q(3, 10**7))]:
        assert 2*10**6/(lower_exp(d*x)*(lower_exp(x)-1)) < target


def strip(m):
    N, M = 2*m, m*(2*m+1)
    z, Z = M-5, M+5
    t = Q(4*N, 4*N-1)
    C = [l*(2*l+1) for l in range(m+1)]
    B = [(l+1)*(2*l+1) for l in range(m)]
    assert z > t*max(B[-1], C[-2])
    ends = [z-t*b for b in B]
    s = sum(t*Z*C[m-j]*(4*j+1)/((z-C[m-j])*ends[j-1]*ends[j])
            for j in range(1, m))
    v = sum(t*(Z+t)*C[m-i]*(4*i+1)/((z-t*C[m-i])*(z-B[i])*(z-B[i-1]))
            for i in range(1, m))
    assert s < 1 and t*M/((z-t)*(1-s)) < Q(499, 100)
    assert v < (z-t)/(Z+1)


def audit(file, small):
    lines = Path(file).read_text().splitlines()
    assert len(lines) == 112
    weights = points = 0
    margins = []
    for m, line in enumerate(lines, 17):
        order, sz, wt, peak, err, grid, tail, margin = re.fullmatch(
            r"m=(\d+) spatial=(\d+x\d+) weights=(\d+) peak=(\S+) err=(\S+) "
            r"grid=(\S+) extra=(\S+) margin=(\S+)", line).groups()
        a, b = map(int, sz.split("x"))
        assert (int(order), a, b) == (m, 6*m+1, 2*m+1)
        w = int(wt)
        if small:
            assert w == 17
        else:
            L, rem = divmod(w-1, 13)
            assert rem == 0 and 7 <= L <= 12 and lower_exp(L) >= 1+24*m
            strip(m)
        assert Q(peak) < 10 and Q(err) < Q(44, 10**7)
        assert Q(margin) > Q(1, 10000)
        assert abs(Q(grid)-Q(tail)-6*(Q(err)+Q(17,10**6))-Q(margin)) < Q(2, 10**5)
        margins.append(Q(margin))
        weights += w
        points += w*a*b
    print(file, weights, points, f"{float(min(margins)):.8f}")


check_constants()
audit("results.txt", False)
audit("small.txt", True)
