"""Exact checks of the even transfer and the polynomial numerator of the test.
The comparison in projection.md is analytic. These are supporting checks.
Run with Python 3.10 or newer, assertions enabled.
"""
from fractions import Fraction as F

def C(i):
    return i*(2*i+1)

def B(i):
    return (i+1)*(2*i+1)

def transfer(m,z,x):
    s=1-x*x
    theta=[F(0)]*(m+1)
    J=theta.copy()
    theta[m]=1
    for i in reversed(range(1,m+1)):
        p=F(2*i-1,2*i)
        r=F(2*i-2,2*i-1) if i>1 else F(1)
        theta[i-1]=(x*x-p*s)*theta[i]+(1+p)*s*x*x*J[i]
        J[i-1]=r*(-(1+p)*theta[i]+(p*x*x-s)*J[i])
    D=[(theta[i]-(z-C(i))*s*J[i]/max(1,2*i))/(z-B(i-1)) for i in range(m+1)]
    return theta,D

def independent(m,z,x):
    s=1-x*x
    p=[F(1),x]
    Z=[2*x,2*x*x-1]
    for n in range(1,2*m):
        for f in [p,Z]:
            f.append(((2*n+1)*x*f[-1]-n*f[-2])/(n+1))
    theta=[];D=[]
    for i in range(m+1):
        c=sum((4*r-1)*p[2*r-1] for r in range(1,i+1))
        W=p[2*i]+sum((4*r+1)*p[2*r] for r in range(i))/(z-B(i-1))
        T=2*i*(x*Z[2*i]-Z[2*i-1]) if i else F(-1)
        L=(x*T-(z-C(i))*s*Z[2*i])/(z-B(i-1))
        theta.append(-p[-1]*T-s*Z[-1]*c)
        D.append(-p[-1]*L-s*Z[-1]*W)
    return theta,D

def check():
    m=9
    z=C(m)+3
    assert sum(F((4*i-1)*z*B(m-i),(z-C(i))*(z-C(i-1))*(z-B(m-i)))
               for i in range(1,m+1))==F(2134519580090816333,2200327783907451408)<1
    for m in range(2,25):
        z=C(m)+F(11,4)
        for x in [F(0),F(1),F(4,5),F(3,7),F(-9,8)]:
            t,d=transfer(m,z,x)
            v,e=independent(m,z,x)
            assert (t,[x*r for r in d])==(v,e)
            assert d[-1]==1/(2*m+F(11,4))
    print('PASS 115 exact polynomial transfer checks')

if __name__=='__main__':
    check()
