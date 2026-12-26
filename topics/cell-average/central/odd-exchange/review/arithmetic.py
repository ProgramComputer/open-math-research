"""Rational checks of margins used in the odd exchange replay."""
from fractions import Fraction as Q
from math import factorial


def atan_bounds(d):
    # Adjacent alternating partial sums at 1/d.
    a=sum(Q((-1)**i,(2*i+1)*d**(2*i+1)) for i in range(20))
    return a,a+Q(1,41*d**41)


lo,hi=atan_bounds(5)
a,b=atan_bounds(239)
lo,hi=16*lo-4*b,16*hi-4*a
center,radius=Q(3.141592653589793),Q(1.e-15)
assert center-radius < lo < hi < center+radius
assert hi/2<Q(1571,1000)
assert Q(1571,1000)**32/factorial(32)<Q(1.e-26)
eps=Q(1,2**52)
err=Q(1,10**307)
# The quotient denominator is positive and at least .005.
assert Q(.01)/2 >= Q(5,1000)
assert (1+eps)**20/(1-eps)**20<1+Q(1,10**14)
assert (1-eps)**20*Q(1.000000000001)>1+Q(1,10**14)
assert (1-eps)**20*Q(4.e-16)>eps/(1-eps)
assert 100*err*10**20/Q(5,1000)<Q(1.e-280)/2
assert Q(9,2)/2**37+Q(1.e-8)+20*eps<Q(1.e-7)
ratio=Q(111,10)
assert 11*(1+eps)**3/(1-eps)**3<ratio
assert (ratio-1)/(ratio+1)<(1-hi*hi/128)**2
print("PASS cosine, roundoff padding, root allowance and grid thresholds")
