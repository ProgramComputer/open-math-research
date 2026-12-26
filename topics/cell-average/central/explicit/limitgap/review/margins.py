"""Additional exact inequalities used in the comparison review."""
from fractions import Fraction as F


def q(x):
    return F(str(x))


eps = F(1, 2**20)
sinc_min = 1-(513*eps)**2/6
assert 513*sinc_min > 512
assert 1/sinc_min <= 1+q(.043)*eps
assert 513**2*eps < q(.252)

# Uniform bend, shifts, direction error and regular terminal states.
g = 1+2*eps**2
assert F(3, 2)*g*g/(1-12*eps**2) < q(1.501)
assert q(1.501)/(4*(2-eps)) < q(.189)
assert q(.252)*(q(.189)*q(2.5)+1+q(1.501)) < 2
assert q(.252)*(6*q(.189)*q(2.5)*eps+q(1.501)) < q(.4)
assert (1-q(1.007)*eps)*q(2.24)**2*(1-q(1.007)*eps) > 5
assert q(1.007)**2 < q(1.01)**2*(1-q(1.007)*eps)
assert 6*(1+q(.4)*eps)*513*eps < q(.003)
assert q(1.4)**2/sinc_min < q(1.41)**2
assert (1+12*eps**2+q(.003)*eps)/sinc_min < q(1.001)
assert q(1.001)*q(1.41) < q(1.42)
assert 2*q(1.01)+q(.043)+12*eps+q(.003) < q(2.5)
assert q(1.83)**2 > F(10, 3)
assert q(1.83)**2/sinc_min < q(1.831)**2
assert q(1.44)**2*3 < q(2.5)**2
assert 513**2+4 < 514**2 and 513+4 < 23**2

# Mixed coefficient, short endpoint and secular ratios.
assert 1+3/(1-eps) < q(4.1)  # P_j/K
assert 2+12*eps < q(2.1)  # coefficient of eps/h in P_(j-1)/K
assert 2/(1-F(3, 2)*eps) < q(2.1)  # coefficient of eps in P_(i-1)/J apart from eps/l
assert 1+12*eps < q(1.01)
assert q(4.1)/2+4 < 7
assert 1/sinc_min**2 < 1+q(.09)*eps
assert q(2.27)*513*eps < 2
assert 1/(F(1, 2)-2*513*eps) < q(2.01)
assert 6/(2-eps)+2*eps < 4
assert 12*eps < 4
assert 5+q(2.1)+q(4.1) < 13
assert 3*q(1.25) < 4
assert 2*q(1.25)*q(1.01) < 13
assert (1+eps+12*eps**2)/2 < q(.501)
assert q(.501)*q(.252) < q(.127)
assert g*(1+12*eps**2)*q(2.24)/(2-eps) < q(1.2)
print("PASS for additional comparison margins")
