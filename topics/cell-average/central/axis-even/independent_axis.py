"""Independent sign test at one rational parameter. Run with Python 3.10+."""
from fractions import Fraction as F
from math import comb

n = 74
t = F(999999937, 10**9)
N = 1 << 360
def c(i):
    return (i+1)*(i+2)//2
def require(ok):
    if not ok:
        raise ArithmeticError("unverified sign")

# Reproduce the scalar equation by summing the increments in y first.
def boundary(z):
    return sum(t*z*(2*j+1)*c(n-j) /
               ((z-t*c(j))*(z-t*c(j-2))*(z-c(n-j)))
               for j in range(0,n+1,2))

def coeff(i,r): # [x^r] P_i
    j=(i-r)//2
    return F((-1)**j*comb(i,j)*comb(2*i-2*j,i),1 << i)

def floor(x):
    return x.numerator//x.denominator
def interval(lo,hi=None):
    if hi is None:
        hi=lo
    return (floor(N*lo),-floor(-N*hi))
def mul(x,y):
    w=[a*b for a in x for b in y]
    return (min(w)//N,-((-max(w))//N))
def add(x,y):
    return (x[0]+y[0],x[1]+y[1])
def scale(x,h):
    return mul(x,interval(h))

lo=c(n)*N+1
hi=2*c(n)*N
while hi-lo>1:
    mid=(lo+hi)//2
    if boundary(F(mid,N))>1:
        lo=mid
    else:
        hi=mid
zl,zu=F(lo,N),F(hi,N)
require(boundary(zl)>1>boundary(zu))
a=interval(1/zu,1/zl)
# Build q(x,0) by summing the increments in x first.
q=[(0,0)]*(n+1)
fn=[(0,0)]*(n+1)
d=[F(0)]*(n+1)
for i in range(0,n+1,2):
    j=n-i
    # x increment equals (2i+1) F_i(a,x)/((1-a c_i)(1-a c_{i-2})).
    def factor(z):
        return (2*i+1)*z**3/((z-c(i))*(z-c(i-2))*(z-t*c(j)))
    k=scale(interval(factor(zu),factor(zl)), (j+1)*coeff(j,0))
    for r in range(0,i+1,2):
        p=coeff(i,r)
        d[r]+=(2*i+1)*p
        fi=add(interval(p),scale(a,d[r]-c(i)*p))
        q[r]=add(q[r],mul(k,fi))
        if i==n:
            fn[r]=fi
def horner(p,x):
    acc=(0,0)
    for y in reversed(p):
        acc=add(y,mul(x,acc))
    return acc
l,h=F('0.04898603892'),F('0.04898603893')
S=interval(l,h)
require(horner(q,interval(l))[0]>0>horner(q,interval(h))[1])
require(horner([scale(p,i+1) for i,p in enumerate(q[1:])],S)[1]<0)
g=scale(add((N,N),scale(a,-t*(c(n)-1))),(n+1)*coeff(n,0))
require(g[1]<horner(fn,S)[0])
# Integrate monomials before evaluating the resulting polynomial at s.
T=[(0,0)]*n
for i in range(2,n+1,2):
    for j in range(0,i,2):
        mom=add(interval(F(1,j+1)),scale(a,-1))
        T[i-1-j]=add(T[i-1-j],mul(mom,q[i]))
require(horner(T,S)[0]>0)
print("PASS, q decreases through zero, B_y < 0 and the axis integral is positive.")
