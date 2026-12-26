"""Exact algebra tests, independent of any SDP solver. Python 3.10+."""
from fractions import Fraction as Q
from random import Random

rng=Random(693)

def row(n):
    return [Q(rng.randint(1,20),rng.randint(1,10)) for _ in range(n)]

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

count=0
for n in range(1,10):
  for _ in range(80):
    h=row(n)
    s=[sum(h[:i]) for i in range(n+1)]
    D=[1+s[i] for i in range(n)]
    raw=row(n+1)
    b=[x/sum(raw) for x in raw[:-1]]
    a=1-sum(b)
    # Generate nonnegative flows with the prescribed demands.
    L=[[Q(0)]*(n+1) for _ in range(n+1)]
    for i,q in enumerate(b):
        nodes=list(range(n))
        nodes.remove(i)
        rng.shuffle(nodes)
        path=[n]+nodes[:rng.randrange(n)]+[i]
        for j,k in zip(path,path[1:]):
            L[j][k]+=q
    psi=L[-1][:-1]
    assert all(sum(L[j][i] for j in range(n+1))-sum(L[i])==b[i] for i in range(n))

    def flow(x,g):
        y=[x-dot(h[:i],g[:i])-g[i] for i in range(n)]+[Q(0)]
        return sum(L[i][j]*g[j]*(y[i]-y[j]) for i in range(n+1) for j in range(n))
    H=row(n)
    g=[u-v for u,v in zip(row(n),row(n))]
    x=row(1)[0]
    for d in [Q(0),Q(1,3)]:
        U=a*a/(2*(1-d))
        A=[b[i]+h[i]*sum(b[i+1:])+a*psi[i]/(2*U) for i in range(n)]
        J=flow(Q(0),g)-dot(psi,g)**2/(4*U)
        t=x-dot(psi,g)/(2*U)
        v=dot(H,g)-dot(A,g)
        diff=x-dot(H,g)-sum(b[i]*(x-dot(h[:i],g[:i])-g[i]) for i in range(n))
        direct=U*x*x+flow(x,g)-diff**2/2
        assert direct==U*t*t+J-(a*t-v)**2/2
        if d:
            assert direct==U*d*(t+a*v/(2*U*d))**2 +J-v*v/(2*d)
        else:
            assert direct==J-v*v/2+a*t*v

    beta=[u/(1-a) for u in b]
    C=a*a/(2*(1-a))
    alpha=[a*(h[i]*(a/(1-a)+sum(beta[:i+1]))-beta[i]) for i in range(n)]
    for i in range(n):
        assert h[i]==(1-a)*(beta[i]+h[i]*sum(beta[i+1:])+alpha[i]/a)
        assert sum(alpha[:i+1])==2*C*s[i+1]+a*sum(beta[j]*(s[i+1]-D[j]) for j in range(i+1))
        g=[Q(j<=i) for j in range(n)]
        direct=flow(x,g)
        form=-x*sum(psi[:i+1])+dot(b[:i+1],D[:i+1])
        form+=sum(L[j][k]*D[j]-L[k][j]*s[i+1] for j in range(i+1) for k in range(i+1,n))
        assert direct==form
        count+=1
    # Last-demand special case.
    r=1/(4*C)
    S=(1+a*r)/(2*C+a)
    assert 1+2*S==1/a**2
print('Exact prefix tests',count)
