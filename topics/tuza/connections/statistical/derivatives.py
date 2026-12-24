from itertools import combinations
from functools import cache
from math import comb

def poly(n):
  es=list(combinations(range(n),2))
  ts=[sum(1<<es.index(e) for e in combinations(t,2)) for t in combinations(range(n),3)]
  @cache
  def ap(s):
    if not s:return (1,)
    # inclusion-exclusion first triangle
    t=next((t for t in ts if not t&~s),0)
    m=s.bit_count()
    if not t:return tuple(comb(m,k) for k in range(m+1))
    r=[0]*m
    y=t
    while y:
      for j,v in enumerate(ap(s^y)):r[j]+=v*(1 if y.bit_count()%2 else -1)
      y=(y-1)&t
    while not r[-1]:r.pop()
    return tuple(r)
  @cache
  def mp(s):
    if not s:return (1,)
    e=s&-s
    r=list(mp(s^e))+[0]
    for t in ts:
      if not t&e or t&~s:continue
      for j,v in enumerate(mp(s^t)):r[j+1]+=v
    return tuple(r if r[-1] else r[:-1])
  return es,ts,ap,mp
def test(n):
  es,ts,ap,mp=poly(n)
  for s in range(1<<len(es)):
    m=s.bit_count()
    a=ap(s);b=mp(s)
    r=[0]*(len(a)+len(b))
    for i,v in enumerate(a):
      for j,w in enumerate(b):
        r[i+j]+=(i+2*j)*v*w
        r[i+j+1]+=(i+2*j-m)*v*w
    if min(r)<0:
      raise AssertionError((n,s,a,b,r))
  print(n,1<<len(es),'labeled graphs passed, complete graph A, M',a,b,flush=True)
if __name__=='__main__':
  import sys
  upto=int(sys.argv[1]) if len(sys.argv)>1 else 6
  if not 1<=upto<=7:raise ValueError('Choose a maximum order from 1 through 7')
  for n in range(1,upto+1):test(n)
  # At x = 10 the center of the book with two pages is blocked too often.
  from fractions import Fraction
  x=10
  blocked=Fraction((1+x)**4-(1+2*x)**2,(1+x)**4+x*(1+2*x)**2)
  packed=Fraction(2*x,1+2*x)
  print('Book center comparison',Fraction(x,1+x)*blocked, 'versus',2*packed/3)
  if Fraction(x,1+x)*blocked <=2*packed/3:raise AssertionError('increase x')
