"""Exact local bounds for isolated preferred spokes."""
from fractions import Fraction as F
from itertools import product

q = F(5,72)
p = lambda g: 1-F(3,4)**g
for g in range(8):
    assert p(g)/2 <= F(1,6)+q*g
    assert F(1,4)+p(g)/2 <= F(1,3)+q*g
assert F(1,2) <= F(1,6)+8*q
assert F(3,4) <= F(1,3)+8*q


def amounts(g,h):
    x,y = p(g),p(h)
    return F(5,12)+q*(g+h)-(x+y+x*y)/2, x*y


states = [amounts(g,h) for g,h in product(range(1,19), repeat=2) if g<=h and g+h<=19]
print('states',len(states))
print('minimum margin',min(a for a,x in states))
assert min(a for a,x in states)>=F(1,20)
assert F(5,12)+20*q-F(3,2)>=F(1,20)
assert F(5,12)+20*q-F(3,2)>=max(min(a+(x-F(1,16))/2**n for a,x in states) for n in range(1,7))

for n in range(1,7):
    margin = min(a+(x-F(1,16))/2**n for a,x in states)
    M = min(1-F(3,4)**n,[0,F(1,4),F(7,16),F(9,16),F(43,64)+F(1,16),F(95,128)+F(1,16),F(221,256)][n])
    slack = min(M-1+F(n,72)+m*margin+F(3,4)**(n-m)*F(17,32)**m for m in range(1,n+1))
    print(n,margin,M,slack)
    assert slack>=0
