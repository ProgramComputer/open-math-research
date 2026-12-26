"""Exact probes of general-mass.md. No optimization dependencies."""
from fractions import Fraction as F
from itertools import accumulate
from random import Random

rng=Random(1701)
p,c=F(19,20),F(1,12)
E=c/(2*p*p*(1+p))
assert 1-c>p*p
assert p*(1+p)/4-(1-p)*E-c/(8*p)-7*c/(6*p)>F(1,3)
assert c*(1+E+7*c/(3*p))/p<F(1,9)


def probe(h,m):
    N=len(h)
    s=list(accumulate(h,initial=F(0)))
    S=s[N]
    T=m*m-m
    M=S*m/(m-1)-m
    W=T-S
    assert 1<=M<=1+s[-2]
    indices=list(range(N))
    D=[1+s[i] for i in indices]
    beta=[F(0)]*N
    for _ in range(5):
        i=rng.choice([a for a in indices if D[a]<=M])
        j=rng.choice([a for a in indices if D[a]>=M])
        if i==j:
            beta[i]+=F(1,5)
        else:
            beta[i]+=(D[j]-M)/(5*(D[j]-D[i]))
            beta[j]+=(M-D[i])/(5*(D[j]-D[i]))
    assert sum(beta)==1 and sum(v*d for v,d in zip(beta,D))==M
    gamma=[(m-1)*(h[i]*sum(beta[:i+1])-beta[i]) for i in indices]
    assert min(gamma)>=0 and sum(gamma)==W
    alpha=[h[i]+gamma[i] for i in indices]
    assert sum(alpha)==T
    f={(-1,i):alpha[i] for i in indices}
    for i in indices:
        for j in indices:
            if i!=j:
                f[i,j]=alpha[i]*beta[j]
    for _ in range(N):
        v=rng.sample(indices,rng.randint(2,N))
        w=F(rng.randrange(1,5),rng.randrange(1,9))
        for i,j in zip(v,v[1:]+v[:1]):
            f[i,j]+=w
    p=[F(1)]
    for H in h:
        p.append(p[-1]*(H-1))
    a=[]
    for j in range(1,N+1):
        x0=F((-1)**j)/p[j]
        prefix=[(-1)**(j-i)*p[i]/p[j] for i in range(j)]
        q=sum(beta[:j])
        P=sum(beta[i]*(s[j]-D[i]) for i in range(j))
        H=1+(m-1)*q
        Z=T-s[j]-(m-1)*P
        reverse=[(l,i,w) for (l,i),w in f.items() if i<j<=l]
        A=1/p[j]**2-H**2
        B=T*(1-q)-H*Z
        C=2*T*(M-s[j]+P)-Z**2
        assert A<=1/p[j]**2-1-2*(m-1)*q
        assert B>=s[j]-m*T*q
        assert C<=S*S-s[j]**2+2*m*T*S*q
        A+=2*sum(w*prefix[i] for l,i,w in reverse)
        B+=sum(w*(1+(1+s[l]-s[j])*prefix[i]) for l,i,w in reverse)
        C+=2*sum(w*(1+s[l]-s[j]) for l,i,w in reverse)
        a.append(p[j]*A)
        for b in (F(-2),F(0),F(1,3)):
            g=prefix+[b]*(N-j)
            X=list(accumulate((-y*v for y,v in zip(g,h)),initial=x0))
            Y=[x-y for x,y in zip(X,g)]+[F(0)]
            V=m*X[N]-(m-1)*sum(Y[i]*beta[i] for i in indices)
            assert V==H-Z*b
            Q=x0*x0-V*V+2*sum(w*g[i]*(Y[l]-Y[i]) for (l,i),w in f.items())
            assert Q==A-2*B*b+C*b*b
    G=[F(rng.randrange(-20,21),5) for _ in indices]
    k=F(rng.randrange(1,20),7)
    X=[F(0)]*N+[m*k+sum(v*g for v,g in zip(gamma,G))]
    for i in reversed(indices):
        X[i]=X[i+1]+h[i]*G[i]
    Y=[X[i]-G[i] for i in indices]
    assert X[-1]-k==(1-1/m)*sum(r*g for r,g in zip(beta,Y))
    U=[y*g for y,g in zip(Y,G)]
    v=k*X[-1]
    L=[sum(h[j]*((2-h[j])*G[j]**2+2*(U[j]-v)) for j in range(i,N))
       for i in indices]
    for i in indices:
        tau=S-s[i]
        assert X[i]**2==X[-1]**2+2*tau*v+L[i]
        lb=X[-1]**2+tau*v+L[i]-(m+W+1)*U[i]-tau*(U[i]-v)
        gap=sum(h[j]*(U[i]-G[j]*Y[i]) for j in range(i,N))
        gap+=(m+W)*U[i]-X[-1]*Y[i]
        assert G[i]**2==lb+gap


count=0
for N in range(3,12):
    for _ in range(6):
        h=[F(rng.randrange(11,21),10) for i in range(N)]
        S=sum(h)
        choices=[F(i,25) for i in range(30,200)
                 if 1<=S*i/(i-25)-F(i,25)<=1+S-h[-1]]
        if not choices:
            continue
        probe(h,rng.choice(choices))
        count+=1
print(f'PASS. General weights, constant bounds and {count} rational probes.')
