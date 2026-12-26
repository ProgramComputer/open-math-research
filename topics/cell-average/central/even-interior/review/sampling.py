"""Exact checks of the angle scales, comparison gaps and 1D cosine tables."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import os
import subprocess
import tempfile

from reconstruct import C

ORDERS = range(18, 31, 2)
RATIOS = [(3, 6, F("6.1")), (4, F("11.5"), F("11.6")), (7, 35, F("35.1"))]


def atan_bounds(d):
    term = lambda j: F((-1)**j, (2*j+1)*d**(2*j+1))
    lo = sum(term(i) for i in range(18))
    return lo, lo+term(18)


def pi_bounds():
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    lo, hi = 16*a-4*d, 16*b-4*c
    assert F(3.141592653589793)-F(1e-15) < lo < hi < F(3.141592653589793)+F(1e-15)
    assert hi < F('3.142')
    assert F('1.571')**32/factorial(32) < F(1e-26)
    scale = 2**72
    n = int(lo*scale)
    assert hi*scale < n+2
    return F(n, scale), F(n+2, scale)


def scalar_bounds():
    for n in ORDERS:
        m, N = n//2, n+1
        M = C(m)
        z = M+6
        # Evaluate the original endpoint kernel at t=1. This bounds z
        # for these orders independently of any large-order estimates.
        end = sum(F(C(i)*C(m-i), (z-C(i))*(z-C(m-i))) for i in range(m+1))
        end -= sum(F(C(i)*C(m-1-i), (z-C(i))*(z-C(m-1-i))) for i in range(m))
        assert end < F(94, 100)
        # Both anisotropy ratios for D, with 1/4 <= t <= 1.
        assert 2*(3*F(M, 4)+6)/N <= N
        assert 2*F(M, N) == n+2
        # w1+w2 at the extreme values of the fixed other variable.
        xrat = F(n*n+2, 2)
        yrat = max(F(n*n+2, n*n+1), F(n*n+1, 2))
        assert max(xrat, yrat) <= (n+1)**2
        assert F(4+n*n, 4) <= (1+F(n, 2))**2
        # Phase-speed bounds for both angular coordinates.
        assert 2*n+8-2+2*(n+1) <= 4*n+10
        for with_D in (0, 1):
            assert (2*n+14-2*(2+with_D) +
                    2*(n+1+1+F(n, 2)+with_D*(n+2))) <= 7*n+22

    eps = F(1, 2**52)
    for p, raw, admitted in RATIOS:
        # Account for outward losses in the two computed extrema and
        # in the comparison threshold. All three numbers are normal.
        assert raw*(1+eps)**2/(1-eps) < admitted
        lower = (1-F(22, 7)**2/(8*p*p))**2
        assert (admitted-1)/(admitted+1) < lower
    print("PASS secular, angular and ratio bounds")


PROBE = r"""
int main(){
    int i,h;
    while(std::scanf("%d %d",&i,&h)==2) {
        Ball b=cospi(i,h);
        std::printf("%a %a\n",b.c,b.r);
    }
}
"""


def angles():
    for n in ORDERS:
        for p, _, _ in RATIOS:
            for length in (p*(4*n+10), p*(7*n+22)):
                assert length%2 == 0
                for i in range(length//2+1):
                    yield i, length


def cosines():
    lo, hi = pi_bounds()
    code = (Path(__file__).resolve().parents[1]/'check.cpp').read_text()
    source = code[:code.index("struct Grid")] + PROBE
    inputs = list(angles())
    data = "".join(f"{i} {h}\n" for i, h in inputs)
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder)/"probe"
        subprocess.run([os.environ.get("CXX", "clang++"), "-std=c++17", "-O3",
                        "-ffp-contract=off", "-x", "c++", "-", "-o", exe],
                       input=source, text=True, check=True)
        lines = subprocess.check_output([exe], input=data, text=True).splitlines()
    assert len(inputs) == len(lines)
    for (i, h), line in zip(inputs, lines):
        mid, rad = (F(float.fromhex(x)) for x in line.split())
        if i == 0 or 2*i == h:
            assert mid == int(i==0) and rad == 0
            continue
        x = lo*i/h
        # Degree 36 with the next even term as an error bound.
        # Account for the angular uncertainty by |cos'| <= 1.
        v = F(1)
        for j in range(36, 0, -2):
            v = 1-v*x*x/(j*(j-1))
        err = (hi-lo)*i/h + x**38/factorial(38)
        assert abs(v-mid)+err < rad
    print(f"PASS all {len(inputs)} one-dimensional cosine entries")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep Python assertions enabled")
    scalar_bounds()
    cosines()
