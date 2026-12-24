"""Check scalar constants in two Tuza cover arguments, using exact arithmetic."""
from fractions import Fraction as Q
from math import comb, factorial

assert Q(3,2)**2*Q(4,5)**4<Q(99,100)**6
assert Q(13,10)*3**6+Q(1,10**5)<1000
# Recheck log(12) < 2.49 by a lower Taylor sum for exp(2.49).
assert sum(Q(249,100)**i/factorial(i) for i in range(12))>12
assert Q(1000*35**127, factorial(127))< Q(5,10**15) < Q(1,10**5*4**6)
def f(d):
    if d == 0: return Q(1)
    if d == 1: return Q(1, 2)
    return max(Q(0), Q(26-3*d, 50))
def g(d):
    return sum(f(k)*comb(d,k) for k in range(d+1))/2**d
for d in range(1,12):
    assert f(d-1)-f(d)>=f(d)-f(d+1)>=0
    assert (d+1)*f(d)-d*(d-1)*(f(d-1)-f(d))<=1
    assert g(d)>=Q(700-65*d,1000)
assert g(3)==Q(101,200) and g(4)==Q(11,25)
assert Q(7,10)-Q(13,200)*Q(40,13)==Q(1,2)
print('Exact scalar checks passed.')
