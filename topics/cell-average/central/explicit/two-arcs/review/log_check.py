"""Check all logarithm calls in the even compact calculation.

Run with Python 3.10+ and the same Clang and libm as the sign test.
Pass the directory containing compact.cpp and states.hpp. Nothing in
that directory is modified. The working directory must be writable.
"""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

# Extract the actual arguments to log in leading(), using all boxes from
# the checker and no diagonal filter. A source edit to the logarithm or
# the box loops must trigger a corresponding review of this probe.
folder = Path(sys.argv[1]).resolve()
src = (folder / "compact.cpp").read_text()
assert src.count("log(") == src.count("log(2*n/w)") == 1
assert "m<256?cols:wideX" in src and "m<256?rows:wideY" in src
probe = r"""
#include <map>
static map<double,double> logs;
static double checked_log(double arg) {
    double result = log(arg);
    assert(isfinite(arg) && isfinite(result));
    auto [it, inserted] = logs.emplace(arg,result);
    assert(inserted || it->second == result);
    return result;
}
"""
src = src[:src.index("    clock_t cl=clock();")]
src = src.replace("log(2*n/w)", "checked_log(2*n/w)")
src = src.replace("struct Lead{", probe + "struct Lead{")
src += r"""
    for (int m=128; m<=4729; m++)
        for (auto x: (m<256?cols:wideX))
            for (auto y: (m<256?rows:wideY))
                leading(x,y,2*m+1);
    for(auto [x,y]:logs) printf("%a %a\n",x,y);
}
"""
with tempfile.TemporaryDirectory(dir=".") as temp:
    source = Path(temp, "probe.cpp")
    binary = Path(temp, "probe").resolve()
    source.write_text(src)
    subprocess.run(["clang++", "-std=c++20", "-O3", "-ffp-contract=off",
                    "-I", str(folder), str(source), "-o", str(binary)], check=True)
    pairs = subprocess.check_output([str(binary)], text=True).splitlines()

S = 2**90
def small(p, q):
    # log(p/q) = 2 atanh((p-q)/(p+q)). Positive Taylor terms up to
    # degree 39. Outward rounding in units of 1/S at every Horner step.
    assert q <= p <= 2*q
    a, b = p-q, p+q
    lo = hi = 0
    for j in range(39, 0, -2):
        lo = S//j + a*a*lo//(b*b)
        hi = -((-S)//j) - ((-a*a*hi)//(b*b))
    # For z <= 1/3, the omitted tail is at most 2*(1/3)^41*9/(41*8).
    tail = -((-18*S)//(41*8*3**41))
    return 2*a*lo//b, -((-2*a*hi)//b) + tail

two_lo, two_hi = small(2, 1)
worst = 0
assert len(pairs) == 59620
for line in pairs:
    x, y = map(float.fromhex, line.split())
    assert 2 <= x <= 19000
    p, q = x.as_integer_ratio()
    k = p.bit_length()-q.bit_length()
    lo, hi = small(p, q << k)
    lo += k*two_lo
    hi += k*two_hi
    r, s = y.as_integer_ratio()
    assert lo <= hi and S % s == 0
    worst = max(worst, r*(S//s)-lo, hi-r*(S//s))
assert worst * 10**16 < 9*S
print(len(pairs), "distinct binary64 inputs including extra boxes")
print("absolute error bound", worst, "/", S, "< 9e-16")
