"""Rational interval test for the two-rate clock law. Python 3.10+."""
from fractions import Fraction as Q
from math import factorial
from itertools import combinations
from functools import cache
class I:
    def __init__(self,a,b=None):
        self.l,self.r = Q(a),Q(a if b is None else b)
        assert self.l <= self.r
    def __neg__(self):return I(-self.r,-self.l)
    def __add__(self,b):
        b=box(b)
        return I(self.l+b.l,self.r+b.r)
    __radd__=__add__
    def __sub__(self,b):return self+-box(b)
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        b=box(b)
        p=[a*c for a in (self.l,self.r) for c in (b.l,b.r)]
        return I(min(p),max(p))
    __rmul__=__mul__
    def __rtruediv__(self,x):return box(x)/self
    def __truediv__(self,b):
        b=box(b)
        assert b.r*b.l>0
        return self*I(1/b.r,1/b.l)
def box(x):return x if isinstance(x,I) else I(x)
# log 2 via arctanh(1/3), first omitted term times 9/8.
l=sum(Q(2,3**k*k) for k in range(1,25,2))
L=I(l,l+Q(9,8)*Q(2,3**25*25))
def exp_mom(a,k):
    # Integral over [0,1] of t^k exp(at), with k=-1 for exp(a).
    assert -Q(3,2)<=a.l<=a.r<=Q(3,2)
    def approx(x):
        return sum(x**j / (factorial(j)*(1 if k==-1 else j+k+1))
                   for j in range(16))
    err=Q(3,2)**16*5/factorial(16)
    return I(approx(a.l)-err,approx(a.r)+err)
def evals(x):
    a=L*(2-3*x)
    e=exp_mom(a,-1)
    j,k,m=[exp_mom(a,i) for i in range(3)]
    return e,L*x*j,L*(j-3*L*x*k),L*L*(9*L*x*m-6*k)
def tangent(x):
    e,b,bp,_=evals(x)
    # F = B(u)+E(u)B(v), u=x+h, v=x-2h
    fu=bp-3*L*e*b
    fv=e*bp
    return -(fu+fv)/(fu-2*fv)
C=tangent(Q(1,3));D=-tangent(Q(1,2))
assert Q(1409,10000)<C.l<=C.r<Q(141,1000)
assert Q(1672,10000)<D.l<=D.r<Q(1673,10000)
print("tangent constants",float(C.l),float(D.l))
# Use outward rounded rational slope endpoints.
for i,j,s,x0 in [(13,43,I('.1409','.141'),Q(1,3)),(42,70,I('-.1673','-.1672'),Q(1,2))]:
    for n in range(i*5,j*5):
        x=I(Q(n,500),Q(n+1,500))
        h=s*(x-x0);u=x+h;v=x-2*h
        a=1+s;b=1-2*s
        e,_,_,buu=evals(u)
        _,bv,bpv,bvv=evals(v)
        fpp=a*a*buu+e*(9*L*L*a*a*bv-6*L*a*b*bpv+b*b*bvv)
        assert fpp.r<0,(n,float(fpp.r))
for n in list(range(14))+list(range(70,100)):
    x=I(Q(n,100),Q(n+1,100))
    h= -x/5 if n<14 else 0
    e,b,_,_=evals(x+h)
    assert (b+e*evals(x-2*h)[1]).r < Q(98,100)
print("clock laws checked")
print("tail",float(Q(11*33**127,factorial(128))))
assert 11*33**127*10**20<factorial(128)
def test(n,missing):
    G=set(combinations(range(n),2))-set(missing)
    T=[set(combinations(t,2)) for t in combinations(range(n),3) if set(combinations(t,2))<=G]
    d,={sum(e in t for t in T) for e in G}
    assert d>0
    @cache
    def pack(H):
        return max((1+pack(H-t) for t in T if t<=H),default=0)
    @cache
    def cover(H):
        t=next((t for t in T if t<=H),None)
        return 0 if t is None else 1+min(cover(H-{e}) for e in t)
    return len(G),len(T),d,pack(frozenset(G)),cover(frozenset(G))
for g in [(4,[]),(5,[]),(6,[]),(6,[(0,1),(2,3),(4,5)])]:
    print(g,test(*g))
