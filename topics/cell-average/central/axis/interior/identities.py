"""Exact spot checks of one-variable transfer identities. No conjecture claims."""
from fractions import Fraction as F
from math import factorial

def poly(n):
    return [F((-1)**((n-j)//2)*factorial(n+j),
              2**n*factorial(j)*factorial((n-j)//2)*factorial((n+j)//2))
            if (n-j)%2==0 else F(0) for j in range(n+1)]
def deriv(p):
    return [j*p[j] for j in range(1,len(p))]
def val(p,x):
    return sum(c*x**j for j,c in enumerate(p))
def mul(p,q):
    v=[F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            v[i+j]+=a*b
    return v

def check(m,x):
    M=m*(2*m+1)
    z=M+F(5,2)
    N=m*(2*m-1)
    r=1-x*x
    R=F(7,13) # arbitrary initial homogeneous additive shift in Q_0
    G=r*R+x/z
    P=[poly(i) for i in range(2*m+1)]
    def mean_delta(p):
        return r*sum(c*sum(x**(i-1-j)*(F(1,j+1)-1/z) for j in range(0,i,2))
                     for i,c in enumerate(p))
    q=[R,x*R-1]
    for n in range(1,2*m):
        q.append(((2*n+1)*x*q[-1]-n*q[-2])/(n+1))
    t=[F(-1)]+[n*(x*q[n]-q[n-1]) for n in range(1,2*m+1)]
    E=P[::2][:-1]+[[a/(2*m) for a in deriv(P[2*m-1])]]
    for j,e in enumerate(E):
        K=(-r*q[2*j]-x/z if j<m else (t[2*m-1]+x*(1-N/z))/(2*m))
        assert mean_delta(e)-G*val(e,x)==K
    for k in range(1,m+1):
        C=k*(2*k+1)
        p=deriv(P[2*k]); c=val(p,x)
        assert mean_delta(p)-G*c==t[2*k]+1-C/z
        for j,e in enumerate(E):
            if j<=k and j<m: D=t[2*k]*val(e,x)+1-C/z
            elif j<m: D=-r*c*q[2*j]-C/z
            else: D=((1-N/z)*C+c*t[2*m-1])/(2*m)
            assert mean_delta(mul(p,e))-G*c*val(e,x)==D
    for i in range(1,m):
        C=i*(2*i+1); j=m-i; w=4*j+1
        B=(j+1)*(2*j+1); b=j*(2*j-1)
        X=val(deriv(P[2*j+1]),x)/(z-B)-val(deriv(P[2*j-1]),x)/(z-b)
        alpha=(z-M)*(z-1)*w/((z-C)*(z-b))
        lhs=(z-M)*(z-1)/(z-C)*X
        rhs=alpha*(val(E[j],x)+(2*m*val(E[m],x)-sum((4*l+1)*val(E[l],x)
                       for l in range(j+1,m)))/(z-B))
        assert lhs==rhs

for m in (2,3,5,7):
    for x in (F(0),F(3,5),F(48,49)):
        check(m,x)
print("PASS 12 rational transfer tests")
