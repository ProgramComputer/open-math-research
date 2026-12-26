"""Exact scalar margins for the N >= 9460 envelope. Python 3.10+, no packages."""
from fractions import Fraction as Q
from math import factorial

assert __debug__

def q(x):
    return Q(str(x))

def exp_above(x, bound, k=40):
    assert sum(x**j / factorial(j) for j in range(k+1)) > bound

E=Q(1,9460)
t=513*E
assert t<q(.055)
s=1-t*t/6
r=1-t*t/2
assert 513*s>512
assert 1/s<q(1.0005) and 1/s-1<q(.168)*t*t
assert 1/r<q(1.002)
tan_ratio=(1-t*t/6+t**4/120)/r
assert tan_ratio<1+q(.335)*t*t
assert q(.335)*(1+E)<q(.337)
assert 6*tan_ratio<q(6.02)
assert s>q(.9995)
assert Q(10,3)/s<q(3.36)
assert q(.8)**2/(q(.999)*s)<q(.802)**2
assert Q(3,2)/q(.999)<q(1.231)**2
assert q(1.4)**2/s<q(1.41)**2

# Symmetric defect and first-row comparison.
assert Q(1,4)+t/6/(1-t/4)<q(.26)
assert Q(1,2)+t/8<q(.51)
assert q(2.06)**2>q(3.36)+16*t
assert q(1.834)**2>q(3.36)
assert q(.235)**2>t
assert (15*q(2.06)/16+q(1.834)/16+q(.235)*(Q(1,64)+Q(1,2)))/6<q(.37)
assert q(1.41)**2+t+q(3.36)<q(2.8)**2
exp_above(q(9.2),9460)
exp_above(q(8.5),4730)
exp_above(q(.693148),2)
assert 1+Q(1,6)+Q(3,4)<q(2.1)

# Bend, lengths and terminal vectors.
g=1+2*E*E
assert Q(3,2)*g*g/(1-12*E**2)<q(1.501)
assert q(1.501)/(4*(2-E))<q(.189)
assert q(.189)*6*q(2.5)<3
X0=1+q(.189)*q(2.5)+q(1.501)*q(2.01)/4
assert 6*X0/s<16
assert 6/s<q(6.1)
assert (1+16*E*t**2+6*E*t)/s<q(1.001)
assert 1-q(.189)*6*q(2.5)*E*t**2-q(1.501)*t**2>0
assert 1+q(1.501)*t**2+3*E*t**2<q(1.01)
assert q(2.24)**2>5
assert 2*q(2.24)<10
assert g*(1+16*E*t**2)/(2-E)<q(.51)
assert g*q(1.501)<q(1.504)
assert 2*g<q(2.01)
assert 2+2*g<5
assert q(1.01)/r<q(1.013)
assert 1/r<q(1.003)
assert r>q(.998)
assert 1-q(1.501)*t**2-3*E*t**2>0

# Coefficient, endpoint and quadrature bounds.
assert 1+12*E<q(1.01)
assert 1+3/(1-E)<q(4.1)
assert 1+2/(1-Q(3,2)*E)<5
assert 2+12*E<q(2.1)
assert q(2.27)*t<q(2.01)
assert 1/(1-E)<q(1.001)
assert (t/(1-E)+2/(2-E))/2<q(.54)
assert 2/(1-2*E)<q(2.001)
assert 2/(1-2*E)<q(2.01)

# Lower bound from the single secular interior estimate.
m=4096
exp_above(q(8.318),m)
assert (Q(2,3)-Q(4,9)*q(.694)
        -(Q(3,4)+Q(1,4*m))*(1+q(8.318))/m)>q(.3565)
assert q(.3565)-q(.20)-q(.145)==q(.0115)
print("PASS, rational scalar margins and positive gap 0.0115")
