from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import prod
def fee(a):
 n=sum(a)
 t=F(3,4)
 return 1-sum(t**(n-i) for i in a)+2*t**n
if __name__=='__main__':
 for n in range(1,16):
  ratios=[(fee(a)/n,a) for a in combinations_with_replacement(range(n+1),3) if sum(a)==n]
  c,a=max(ratios)
  assert 72*c<5
  print(n,a,c,float(c))
