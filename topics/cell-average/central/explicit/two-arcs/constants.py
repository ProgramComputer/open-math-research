"""Dyadic grids, branch separation and leading tail constants."""
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def sine_lower(x):
    return x - x**3/6 + x**5/120 - x**7/5040


data = Path(__file__).with_name("compact.cpp").read_text()
for keys, lower, upper, last in [(("cols", "rows"),128,255,265),
                                 (("wideX", "wideY"),256,4729,228)]:
    N = 2*lower+1
    assert N*sine_lower(Q(last, N)) > 220
    for axis, name in enumerate(keys):
        line = next(line for line in data.splitlines() if "vector<Box> "+name+"=" in line)
        boxes = re.findall(r"\{([0-9.]+),([0-9.]+),([0-9]+)\}",line)
        end = 1
        for b,h,k in boxes:
            start, step, count = Q(b),Q(h),int(k)
            assert 0 < start <= end and count >= 1
            assert (8*start).denominator == (8*step).denominator == 1
            assert 0 < step <= (Q(7,4) if axis else Q(9,8))
            assert start-10*step/4 >= Q(1,4)
            end = start+step*count
            assert end+11*step/4 < 273
            assert end/N < Q(104,100)
            if not axis:
                for m in range(lower, upper+1):
                    # Bound each sine by the degree-seven and degree-nine partial sums.
                    x = end/(2*m+1)
                    v = sine_lower(x)
                    assert v > Q("0.50000001") or v+x**9/factorial(9) < Q("0.49999999")
        assert end >= last
        print(name,len(boxes),"intervals through",end)

assert sum(Q(comb(2*j,j),4**j) for j in range(2,11)) < Q("2.21")
assert (Q("2.02")*Q("1.125")/8)**22 < Q("1e-12")
assert (Q("1.02")*Q("1.125")/8)**22 < Q("3e-19")
assert (Q("1.75")/8)**22 < Q("3.1e-15")
assert sum(Q("8.47")**k/factorial(k) for k in range(31)) > 4729
print("grid coverage, branch separation and tails passed")
