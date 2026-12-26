"""Small exact identity tests for last-mass.md. No SDP solver required."""
from fractions import Fraction as F
from itertools import accumulate
from random import Random

rng = Random(693)


def constants():
    p, c = F(23,25), F(3,20)
    E = c / (2*p*p*(1+p))
    assert p*p < 1-c
    assert p*(1+p)/4 - (1-p)*E - c/(8*p) > F(5,12)
    assert c*(1+E)/p < F(5,12)**2
    assert 32**2-3 > 30*(2+32+F(1,64))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def plus(a,b,c=1):
    return tuple(x+c*y for x,y in zip(a,b))


def quad(h,z):
    """Random cycles plus a star-to-terminal contribution for every source."""
    n=len(h)
    S=list(accumulate(h,initial=F(0)))
    D=1+S[n]
    T=D+z
    p=[F(1)]
    for H in h:
        p.append(p[-1]*(H-1))
    f={(i,j):F(0) for i in range(-1,n+1) for j in range(n+1) if i!=j}
    for i in range(n):
        f[-1,i]=f[i,n]=h[i]
    f[-1,n]=1+z
    for _ in range(n+1):
        v=rng.sample(range(n+1),rng.randint(2,n+1))
        w=F(rng.randrange(1,5),rng.randrange(1,9))
        for i,j in zip(v,v[1:]+v[:1]):
            f[i,j]+=w
    # The flow has correct balance but need not be PSD.
    a,b,c=[],[],[]
    for j in range(1,n+1):
        x0=F((-1)**j)/p[j]
        prefix=[(-1)**(j-i)*p[i]/p[j] for i in range(j)]
        reverse=[(l,i,w) for (l,i),w in f.items() if i<j<=l]
        A=1/p[j]**2-1+2*sum(w*prefix[i] for l,i,w in reverse)
        B=S[j]+sum(w*(1+(1+S[l]-S[j])*prefix[i]) for l,i,w in reverse)
        C=D**2-S[j]**2-z**2+2*sum(w*(1+S[l]-S[j]) for l,i,w in reverse)
        a.append(p[j]*A)
        b.append(p[j]*B)
        c.append(p[j]*C)
        for d in (F(-2),F(0),F(1,3)):
            g=prefix+[d]*(n+1-j)
            X=list(accumulate((-H*G for H,G in zip(h,g)),initial=x0))
            assert X[j]==1
            Y=[x-y for x,y in zip(X,g)]+[F(0)]  # star indexed -1
            Q=x0**2-(X[n]-(1+z)*g[n])**2 + 2*sum(
                w*g[i]*(Y[l]-Y[i]) for (l,i),w in f.items())
            assert Q==A-2*B*d+C*d*d
    for r in range(1,n+1):
        J=sum(w*p[i] for (l,i),w in f.items()
              if i<min(l,r) and (min(l,r)-i)%2)
        assert sum(a[:r])==sum(1/v-v for v in p[1:r+1])-2*J
        count=sum(w*max(0,min(l,r)-i) for (l,i),w in f.items())
        assert sum(b[:r]) >= (dot(p[1:r+1],S[1:r+1])
                               -(1-p[r])*count-(D-S[r])*J)
        assert sum((S[i+1]**2-S[i]**2)*(S[r]-S[i])
                   for i in range(r)) >= S[r]**3/3


def budget(h,m,r):
    """Operate in the rational Gram basis g_n,k, allowing nonoptimal data."""
    n=len(h)
    S=list(accumulate(h,initial=F(0)))
    D=1+S[n]
    T=m*m-m
    z=T-D
    t=z/m
    assert 0<=t<=1
    K=t+(1-t)*r
    def prod(x,y):
        return x[0]*y[0]+r*(x[0]*y[1]+x[1]*y[0])+K*x[1]*y[1]
    def sq(x):
        return prod(x,x)
    G=[(F(rng.randrange(-3,4),5),F(rng.randrange(-7,8),3))
       for _ in h]+[(F(1),F(0))]
    X=[None]*n+[(1+z,m)]
    for i in reversed(range(n)):
        X[i]=plus(X[i+1],G[i],h[i])
    Y=[plus(x,g,-1) for x,g in zip(X,G)]
    U=[prod(g,y) for g,y in zip(G,Y)]
    u=m*(t+r)
    w=t*r
    v=u-w
    assert u==U[n]==prod((0,1),Y[n])
    assert K+(1-1/m)*u==v
    e=[ui-v for ui in U]
    L=[sum(h[j]*((2-h[j])*sq(G[j])+2*e[j]) for j in range(i,n))
       for i in range(n+1)]
    assert L[0]-z*z+1-2*S[n]*w == sq(X[0])-sq(plus(X[n],G[n],-1-z))-2*T*u
    for i in range(n):
        c=1+z+m
        tau=S[n]-S[i]
        assert sq(X[i])==sq(X[n])+2*tau*v+L[i]
        low=1+(1+c)*w+tau*v+L[i]-(1+c+tau)*e[i]
        slack=c*U[i]-prod(X[n],Y[i])+sum(
            h[j]*(U[i]-prod(G[j],Y[i])) for j in range(i,n))
        assert sq(G[i])==low+slack


constants()
count=0
for n in range(1,11):
    for _ in range(8):
        h=[F(rng.randrange(11,21),10) for i in range(n)]
        D=1+sum(h)
        choices=[F(j,20) for j in range(20,130)
                 if 0<=F(j,20)**2-F(j,20)-D<=F(j,20)]
        m=rng.choice(choices)
        quad(h,m*m-m-D)
        budget(h,m,F(rng.randrange(21),20))
        count+=1
print(f'PASS. Rational constants and {count} dual and distance tests.')
