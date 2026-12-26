"""Enclose the actual inputs used by the radial certificate.

Run with the same Python 3.10+ and NumPy as the radial test. Pass
the directory containing panels.py. Run with assertions enabled.
"""
import ast
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
folder = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(folder))
import panels

# Exercise panels.nodes and extract the actual lambda expression from
# panels.factors. The latter does not depend on the angle or order.
tree = ast.parse((folder/"panels.py").read_text())
fn, = [f for f in tree.body if isinstance(f, ast.FunctionDef) and f.name=="factors"]
first = fn.body[0]
assert isinstance(first, ast.Assign) and ast.unparse(first.targets[0]) == "lamb"
assert ast.unparse(first.value) == "float((Decimal(logratio) / 8).exp())"
def weight(logratio):
    return float((panels.Decimal(logratio)/8).exp())

# Enclose exp(p/q) with rational arithmetic. Evaluate the Taylor series
# through degree 42 at |p|/(64q) <= 1. The rest is at most 2/43!
# by the geometric bound. Round each Horner step and each of the six
# squarings outward, to integer multiples of 1/S.
S = 2**155
def bounds(p,q):
    a,b = abs(p),64*q
    assert 0 <= a <= b
    lo = hi = S
    for j in range(42,0,-1):
        lo = S + a*lo//(j*b)
        hi = S - ((-a*hi)//(j*b))
    hi -= (-2*S)//factorial(43)
    for i in range(6):
        lo, hi = lo*lo//S, -((-hi*hi)//S)
    assert 0 < lo <= hi
    return (Q(lo,S),Q(hi,S)) if p >= 0 else (Q(S,hi),Q(S,lo))

fixed, h, l = panels.nodes()
assert (panels.LOW, panels.UP) == (-1500,2600)
assert len(fixed)==5402 and len(h)==len(l)==4101 and fixed[-1]==2**60
# Check all admissible fixed-point Taylor steps in both directions.
# The certificate uses only frequencies up to 522 and possibly fewer
# than these 5401 steps. The bounds here precede any integer truncation.
points = list(map(int, fixed))
assert points[0] * 10**12 > 2**60 and points[0] < 4_000_000
for a,b in zip(points,points[1:]):
    assert 0 < b-a and 100*522*(b-a) < 132*2**60
    assert 1000*(b-a) < 11*a
errors = []
for j in range(-2700,2701):
    lo, hi = bounds(-j,100)
    for value in (1/(1+lo),1/(1+hi)):
        assert abs(2**60*value - int(fixed[j+2700])) < 1
        if -1500 <= j <= 2600:
            errors.append(abs(Q(float(h[j+1500]))/value - 1))
        if -1500 <= -j <= 2600:
            errors.append(abs(Q(float(l[1500-j]))/value - 1))
for k in range(-447,232):
    for value in bounds(k,8):
        errors.append(abs(Q(weight(k))/value - 1))
assert len(errors) == 2*(2*4101+679)
assert max(errors) < Q("5e-16")
print("5401 logistic nodes within 1 fixed-point unit, plus exact endpoint")
print("8202 logistic conversions and 679 weights, relative error < 5e-16")
print("Python",sys.version.split()[0],"NumPy",panels.np.__version__)
