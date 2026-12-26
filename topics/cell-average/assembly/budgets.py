"""Rational checks of numerical allowances used in the finite and radial tests.

These are inequalities between stated bounds. They do not validate the
mathematical reduction, operation count or the machine's rounding mode.
"""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
u = Q(1,2**53)
def gamma(k):
    assert u*k < 1
    return (k*u)/(1-k*u)

# Degree-30 cosine for the ball codes, degree-82 and degree-110
# exponential remainders. e < 3 by comparison with a geometric series.
assert Q('1.571')**32 / factorial(32) < Q(1.e-26)
assert 3**13 * Q('12.1')**83 / factorial(83) < Q(1.e-25)
assert 3**18 * 18**111 < Q(1.e-24)*factorial(111)
assert gamma(20) < Q('1e-14')
assert (1-u)**20*Q(1.000000000001) > 1+Q('1e-14')
assert (1-u)**20*Q(4.e-16)>u/(1-u)
# A subnormal sum of nonnegative binary64 numbers is exact. Hence no
# error in that sum is subsequently amplified by a radius in a product.
# The quotient numerator can have an underflow multiplied by 2e15.
assert 100*Q('1e-307')*Q('2.1e15') < Q(1.e-280)
# Every one of the five finite even direct sums has at most 126 terms.
assert gamma(127) < Q('1e-13')
assert Q('1e-307')*254/(1-127*u) < Q('1e-240')
# 1.259 < cube root of 2 and 2.802 < cube root of 22.
assert Q('1.259')**3 < 2 and Q('2.802')**3 < 22
assert Q('.123')**2*Q('4.061')**3 > 1
assert Q('.123')*Q('1.415')*255*Q('2e-14') + Q('1e-14') < Q('1e-12')
print('PASS ball remainders, padding, weight gradient and 126-term products')

# Rotations with a diagonal contraction. Euclidean perturbation by
# errors in sine and cosine is their Euclidean norm times input norm.
assert Q('1.415')**2 > 2
assert Q('1.01')*Q('1.415')*Q('4e-15') < Q('6e-15')
assert 9459*Q('1e-14') < Q('1e-10')
# Absolute mass of a coefficient sum in the even compact test.
eps = Q('1e-10')
A, K, T = 24, 11, 6000
val = [2*A+4*K,410*A+Q('1.5')*T]
err = [7*A+8*T+8*K,440*A+Q('1.6')*T]
row = [Q('1.5'),Q('.51')]
rerr = [Q('1.5'),Q('4.2')]
mass = sum(v*w for v,w in zip(val,row))
loss = eps*sum(e*w+(v+eps*e)*r for v,e,w,r in zip(val,err,row,rerr))
assert mass+loss<10000 and loss<Q('.000017')
assert gamma(4735)*10000<Q('1e-8')
# For M_0, M_1, M_2, M_4, stencil norms are 1,2,1,1.
# For e and b=v+e the multipliers are <5 and <6. The error
# e*b'+v*e' costs at most (5*6+1*5) times the product error.
assert 2+Q('.5')+Q('2.21')<5 and 5*6+5<36
assert 36*(loss+Q('1e-11')*10000)+Q('1e-7')<Q('.00065')
assert 6*loss+Q('1e-6')<Q('.00015')
print('PASS compact state, product and interpolation allowances')

# Radial literal ordered products. Norm of the real first column
# terminal U is bounded by sqrt(1+4/c^2) for c >= 49/64.
assert 1+4*Q(64,49)**2 < 9
assert 64 < Q('1.31')*49
# Component errors are at most 2e-12 by the fixed-point analysis.
r = Q('1.415')*Q('2e-12')
assert r*3 < Q('1e-11') and 2*r+r*r<Q('7e-12')
# Changing H_R and the E transfer in the first term, D and the C
# transfer in the second. Use the rounded inputs only at this stage.
assert Q('1e-11')+(3+Q('1e-11'))*Q('7e-12') < Q('4e-11')
assert Q('3e-12')*3+(Q('.5')+Q('3e-12'))*Q('1e-11') < Q('1.6e-11')
assert 2*4101+1+5*8+20*3+50*4+100 <= 9000
g, gd = 83, 13200000
assert gamma(9000)*(8*(g+Q('1.31')*gd)+4*(522*g+gd))<Q('.0002')
assert Q('4e-11')*(g+Q('1.31')*gd)+Q('1.6e-11')*(522*g+gd)<Q('.001')
assert Q('.0012')+Q('.001')+Q('.0002') < Q('.004')
assert Q('.134')+8*Q('.004')+Q('.0001')+Q('.0041')+Q('.004') < Q('.175')
print('PASS radial contractions, ordered products and stricter odd threshold')
