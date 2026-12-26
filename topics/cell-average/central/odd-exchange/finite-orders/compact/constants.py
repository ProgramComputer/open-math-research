"""Rational spot checks of the uniform scalar and arithmetic estimates.

These tests verify the comparisons between explicit majorants in the papers.
The proofs of the majorants and the per-order tests are separate.
"""

from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def trig(y):
    """Alternating lower bounds on sine and cosine for 0 <= y <= .7."""
    assert 0 <= y <= Q('.7')
    return y-y**3/6+y**5/120-y**7/5040, 1-y*y/2+y**4/24-y**6/720


n = 258
last = 8190
M = n*(n+1)//2
sigma = Q('2.905')
assert 1 / (1-Q('.6557')) < sigma
assert M*Q('.0001') > 3
assert n*trig(Q(173,n))[0] > 160
assert trig(Q(180,n))[1] > Q('.76')
assert n*trig(Q('1.25')/n)[0] > Q('1.24')+Q('1e-8')
assert n*trig(Q('3.2')/n)[0] > Q('3.19')
assert n*trig(Q(3,n))[0] > Q('2.99')+Q('1e-8')
assert n*trig(Q('.6')/n)[0] > Q('.55')

# Exterior terminal constants and the order-dependent correction.
vm = sigma*(Q('.0085')+Q(3,M)+Q(1,M-1))
assert vm < Q('.0252')
assert sigma*(1+Q(1,M-1))/(1-vm) < 3
r = (1-vm)*(1-Q(3,n))
assert r > Q('.96') and 1/r < Q('1.04')
assert (1+vm)/(1-Q(3,n)) < Q('1.043') and 1/r < Q('1.043')
scale = 1+Q(2,M)
assert Q('1.043')*(1+Q(1,M-1)) < Q('1.05')
assert (1+vm)*scale/r < Q('1.08')
assert sigma*scale**2/r < Q('3.1')
assert sigma*(Q('2.2')+Q(3*n,M)+Q(n,M-1)) < Q('6.5')
assert n*(1/(1-Q('6.5')/n)/(1-Q(3,n))-1) < 10

# Compact lower cutoffs and the restricted reversed direction.
t = Q('2.57')
assert Q(M,2)*(Q('3.2')/n)**2 <= t
assert 1-t/2+t*t/12-t**3/144-t*t/(3*M) > Q('.14')
assert 1-Q(M,2)*(Q('1.25')/n)**2 > Q('.60')
R = Q('3.19')
assert Q('.8')**2/R < Q('.449')**2
assert (Q('1.6')/R)**2*(2*R+1)/(2*R-1)/R < Q('.34')**2
assert Q('.96')*Q('.60')-Q('1.026')*Q('.449')*Q('1.0001') > Q('.017')
assert 1/trig(Q(6,n))[1] < Q('1.001')
assert (Q('.2')*M+3)*Q('1.001')/(Q('.8')*n*n) < Q('.127')
assert 6*Q('.127')+Q('.001') < 1
assert (1+Q('.414214'))**2 > 2

# Analytic tails for the two separated interpolation channels.
L, T = Q('20.01'), Q(8201)
col1, col2 = 6*L, Q('1.5')*(T+180*L)
assert col1 < 121 and col2 < 18000
tail_x = (col1+Q('1.5')*(T+last*L))*Q(9,32)**22
tail_y = Q(1,4)**22
assert tail_x < Q('2.1e-7') and tail_y < Q('6e-14')
assert 6*tail_x+tail_y*(6*(col1+col2)+tail_x) < Q('.000003')
assert Q('.7')**30/factorial(30) < Q('1e-32')

# Rounding propagation given the sample budgets in Section 5.
eps = Q('1e-10')
ec1, ec2 = eps*(10*L+6*T), eps*(1000*L+6*T)
assert ec1 < Q('5e-6') and ec2 < Q('7e-6')
assert (1+Q(1,2**53))**4095-1 < Q('1e-12')
prod = ec1+Q('.51')*ec2+eps*((col1+ec1)+2*(col2+ec2))
assert prod+Q('1e-15')*(col1+col2) < Q('1.3e-5')
assert Q('1.3e-5')+Q('1e-12')*(col1+col2) < Q('1.4e-5')
assert 3*3*Q('1.4e-5')+Q('1e-7') < Q('.0002')
assert 36*(Q('1.3e-5') + Q('1e-11')*(121+Q('.51')*18000)) < Q('.0005')
coefs = Q(3,n)+Q(6,3*n-3)+Q(3,2*n-1)+Q(10,n)+6*Q(173,n)/Q('.76')/n
assert coefs < Q('.1')
assert (Q('.0005')+Q('.000003'))*(1+coefs)+Q('.0002')+Q('1e-6') < Q('.001')
print("PASS scalar comparisons, interpolation tails and rounding budgets")
