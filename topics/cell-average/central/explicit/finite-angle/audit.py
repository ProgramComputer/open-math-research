"""Audit the spatial and spectral parameters and check the order logs."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import re
import sys


def lower_exp(x):
    return sum(F(x)**i/factorial(i) for i in range(120))


def scalars(m, top):
    c = [(i+1)*(2*i+1) for i in range(m+1)]
    M = c[-1]

    def sec(d):
        z = M+d
        return sum(z*F((4*i+1)*c[m-i]) /
                   ((z-c[i])*(z-(c[i-1] if i else 0))*(z-c[m-i]))
                   for i in range(m+1))

    assert F(5) <= top <= F(56, 10)
    assert sec(top) > 1 > sec(6)
    q = F(49, 10)
    bound = M/((M-1)*q) + sum(
        M*(4*i+1)*c[m-i]/((M-c[i])*(M-c[i-1])*(M+q-c[m-i]))
        for i in range(1, m))
    assert bound < F(865, 1000)
    return bound


def size(m, vertical):
    # One count per subinterval and one terminal point.
    N = 2*m+1
    total = 1
    for j in range(24):
        d = min(j, 23-j)
        freq = 2*N+18
        if d:
            freq += ((24+d-1)//d)*(1+int(vertical))
        else:
            freq += (N+1)//2
            if vertical:
                freq += 2*N if j == 0 else 2*((N+3)//4)
        total += (108*freq+999)//1000
    return total


def check(path, first=16, last=127):
    lines = Path(path).read_text().splitlines()
    assert len(lines) == 2*(last-first+1)
    pattern = re.compile(r"m=(\d+) ([LS]) q=(\d+/10) spatial=(\d+)x(\d+) slices=(\d+)"
                         r" low=(\S+) high=(\S+) fourth=(\S+) err=(\S+) margin=(\S+)")
    worst = F(0)
    least = [F(1)]*2
    count = points = 0
    for line, row in enumerate(lines):
        m = line//2+first
        a, chart, b, x, y, g, *numbers = pattern.fullmatch(row).groups()
        assert int(a) == m and chart == "LS"[line % 2]
        assert (int(x), int(y)) == (size(m, False), size(m, True))
        assert F(b) == prev if line % 2 else True
        if chart == "L":
            prev = F(b)
            worst = max(worst, scalars(m, prev))
            l, rest = divmod(int(g)-1, 30)
            assert rest == 0 and 10 <= l <= 16
            assert lower_exp(l) > 110*(m+1)*(2*m+1)
        else:
            assert int(g) == 43
        count += int(g)
        points += int(x)*int(y)*int(g)
        lo, hi, d2, err, margin = map(F, numbers)
        assert 0 < lo < hi < 10 and 0 <= err < F(1, 1000)
        assert margin > F(1, 10000)
        cost = F(315, 100)*d2+6*(err+F(1, 100000))
        assert abs(margin-(lo-cost-(hi+cost)/20)) < F(1, 100000)
        least[line%2] = min(least[line%2], margin)
    print(path, "orders", last-first+1, "slices", count, "points", points)
    print("max S", float(worst), "min displayed margins", *(float(x) for x in least))


if not __debug__:
    raise RuntimeError("Enable assertions")
for d, s in [(336, F(26, 160)), (29, F(19, 10))]:
    assert 2*10**15/(lower_exp(d*s)*(lower_exp(s)-1)) < F(1, 10**6)
assert F(355,113)*1000/(96*108) < F(304,1000)
a = F(304,1000)
assert (1-a*a/2+a**4/24-a**6/720)**2 > F(91,100)
check(*sys.argv[1:2], *[int(n) for n in sys.argv[2:]])
