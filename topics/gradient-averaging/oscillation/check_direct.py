"""Independent rational probes of direct.md. Run with assertions enabled."""
from fractions import Fraction as F
from itertools import accumulate
from math import isqrt
from random import Random

rng=Random(73693)


def root_box(x):
    scale=10**25
    i=isqrt((x.numerator*scale**2)//x.denominator)
    a,b=F(i,scale),F(i+1,scale)
    assert a*a<=x<b*b
    return a,b


def lower(h):
    """Form all scalar sites and enclose the actual direct-sum slacks."""
    N=len(h)
    s=list(accumulate(h,initial=F(0)))
    S=s[-1]
    r=next(j for j in range(N+1) if 16*s[j]>=15*S)
    P=S/4-1
    p=F(1)
    # Star is the last coordinate in each data array.
    I=[[F(0)]*(N+2) for _ in range(N+2)]
    old=gap=F(0)
    for j in range(1,r+1):
        p*=h[j-1]-1
        assert p>=F(97,100)
        Z=1+P+S-s[j]
        lo,hi=root_box(p*p*Z)
        x=F((-1)**j)/p
        old+=hi*x*x
        g=[]; y=[]; u=[]
        for i in range(N+1):
            g.append(x if i<j else 1/Z)
            y.append(x-g[i])
            u.append(g[i]*y[i])
            if i<N:
                x-=h[i]*g[i]
        assert y[-1]==P/Z
        gap+=lo*(u[-1]+g[-1]**2/2)
        g.append(F(0));y.append(F(0));u.append(F(0))
        for i in range(N+2):
            for k in range(N+2):
                z=u[i]-u[k]-g[k]*(y[i]-y[k])
                if z:
                    I[i][k]+=z*(hi if z<0 else lo)
    assert min(map(min,I))>=0
    assert 2*(S+root_box(S)[0])*gap>old
    return (N+2)*(N+1)


def upper(h):
    """Check the distance and averaging-weight expansions on arbitrary vectors."""
    N=len(h)
    s=list(accumulate(h,initial=F(0)))
    S=s[-1]
    assert S>=128
    r=next(j for j in range(N+1) if 16*s[j]>=15*S)
    t=[S-z for z in s]
    l=next(j for j in range(N+1) if 4*t[j]<=3*t[r])
    assert t[r]>3*S/64
    assert sum(z*(2-z) for z in h[:r])>F(1,20)
    a=[h[i]/(s[l]-s[r]) if r<=i<l else F(0) for i in range(N)]
    assert sum(a)==1
    w=[H+(F(9,8)*H*sum(a[:i+1])-t[i]*a[i])/40 for i,H in enumerate(h)]
    assert min(w)>0
    assert sum(w)==S+sum(a[i]*t[i] for i in range(N))/320
    assert sum(w)>S+9*S/81920
    g=[F(rng.randrange(-7,8),5) for i in range(N)]
    u=[F(rng.randrange(-13,14),7) for i in range(N)]
    x=list(accumulate((-G*H for G,H in zip(g,h)),initial=F(3,5)))
    y=[X-G for X,G in zip(x,g)]
    z=x[-1]
    L=F(1,4)
    total=F(0)
    for i in range(r,l):
        H=sum(h[j]*u[j] for j in range(i,N))
        rhs=(1+L/2)*H-t[i]*u[i]-L*L*z*z/(4*(1-L))
        R=sum(h[j]*((2-h[j])*g[j]**2+2*(u[i]-u[j]-g[j]*(y[i]-y[j])))
              for j in range(i,N))
        slack=(x[i]+z-2*y[i])**2/4+R/2+((1-L)*x[i]-z)**2/(4*(1-L))
        slack+=L*(x[i]**2-z*z-2*H)/4
        assert g[i]**2==rhs+slack
        total+=a[i]*rhs
    assert F(959,960)*z*z+2*sum(v*f for v,f in zip(w,u))==(
        z*z+2*sum(v*f for v,f in zip(h,u))+total/20)
    return l-r


p=F(97,100)
assert p*p*(1+p)/2*F(192,175)==F(5560719,5468750)>1
assert F(8-2)**2>=4*8
assert 1-p*p>F(1,20)
assert F(959,960)>F(1799,1800)**2
assert F(128,100)>F(1,10)+1+F(1,20000)
assert F(9,81920)>F(1,18000)+F(1,20000)
witnesses=sum(lower([F(2)]*n) for n in (4,7,16,20))
witnesses+=lower([F(1999,1000)]*18)
witnesses+=lower([F(2)-F(i%4,5000) for i in range(26)])
distances=upper([F(1)]*128)
distances+=upper([F(3,2)]*86)
distances+=upper([F(19,10)]+[F(2)]*64)
for n in (95,120,155,200,320):
    distances+=upper([F(rng.randint(10,20),10) for _ in range(n)])
print(f'PASS. {witnesses} ordered interpolation comparisons and {distances} distance identities.')
