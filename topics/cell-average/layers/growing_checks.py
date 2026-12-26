"""Exact algebra checks of (6),(7),(11) in growing.md, at a rational deformation.
No positivity claims from the instance. Python 3 standard library.
"""
from fractions import Fraction as F
from math import comb,prod
from functools import lru_cache

def plus(a,b):return [x+y for x,y in zip(a+[0]*len(b),b+[0]*len(a))][:max(len(a),len(b))]
def scale(a,x):return [x*y for y in a]
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c

@lru_cache(None)
def T(i):
    if i==0:return [1]
    if i==1:return [0,1]
    return plus([0]+scale(T(i-1),2),scale(T(i-2),-1))
def P(i):return [F((-1)**((i-l)//2)*comb(i,(i-l)//2)*comb(i+l,i),2**i) if (i-l)%2==0 else F(0) for l in range(i+1)]
def D(i):return [j*v for j,v in enumerate(P(i+1)) if j]
def c(i):return F(comb(2*i,i),4**i)
def d(i):return (2*i+1)*c(i)
def star(i):return [d(j)*d(i-j)/d(i) for j in range(i+1)]

def run(m,J):
    n=2*m-1
    z=F(m*(2*m+1)+2)
    H=lambda i:z-(i+1)*(i+2)//2
    rows=[]
    q={}
    for i in range(1,n+1,2):
        for j in (n-i,n-2-i):
            if j<0:continue
            w=(-1)**((n-i-j)//2)*H(n)*H(0)*d(i)*d(j)/(d(n)*H(i)*H(j))
            rows.append((i,j,w))
            for a,u in enumerate(D(i)):
                for b,v in enumerate(D(j)):
                    if u*v:q[a,b]=q.get((a,b),0)+w*u*v/d(i)/d(j)
    corner=H(n)*H(0)/(z*z*d(n)*sum(q.values()))
    def L(i,j):
        if i%2 or j%2:return F(0)
        return (F(1,i+1)-1/z)*(F(1,j+1)-1/z)-corner
    U={(i,j):L(i,j) for i in range(2*n+1) for j in range(2*n+1-i)}
    for h in range(1,J+1):
        degree=2*n+2*h
        ell=degree//4+1
        a=[]
        for k in range(ell):
            row=[F(0)]*(ell+1)
            for (i,j),w in q.items():
                x=i+degree-2*k-n;y=j+2*k
                if i+j<n:row[-1]-=w*U[x,y]
                else:row[min(x,y)//2]+=w
            a.append(row)
        for k in range(ell):
            a[k]=scale(a[k],1/a[k][k])
            for l in range(ell):
                if l!=k:a[l]=plus(a[l],scale(a[k],-a[l][k]))
        for x in range(0,degree+1,2):
            y=degree-x
            U[x,y]=a[min(x,y)//2][-1]
    moment=lambda i,j:0 if i%2 or j%2 else U[i,j]-L(i,j)
    def M(A,B):
        i=n-1+2*A;j=n-1+2*B
        if min(i,j)<0 or i+j<=2*n:return F(0)
        return sum(moment(a,b)*u*v for a,u in enumerate(T(i)) for b,v in enumerate(T(j)) if u*v)/(2 if i*j==0 else 1)
    M=lru_cache(None)(M)
    @lru_cache(None)
    def N(A,B):return sum(d(p)*d(q)*M(A-p,B-q) for p in range(J) for q in range(J-p))
    def row(A,B,i,j):return sum(u*v*M(A-p,B-q) for p,u in enumerate(star(i)) for q,v in enumerate(star(j)))
    equations=0
    for h in range(1,J+1):
        for B in range(1-m,(h+1)//2+1):
            A=h+1-B
            s=2*A-1;r=n-1+2*B
            R=-sum(w*u*v*L(i+a,j+b) for (i,j),w in q.items() for a,u in enumerate(T(s)) for b,v in enumerate(T(r)) if u*v)
            terms=sum(w*row(A-(n-i)//2,B0+j//2,i,j) for i,j,w in rows if i<n for B0 in (B,2-2*m-B))
            assert R-terms==(2 if r==0 else 1)*row(A,B,n,0)
            equations+=1
    def basis(i):
        if i<2:return P(i)
        return plus(P(i),scale(D(i-2),1/H(i-2)))
    coeff=[F(1)]
    for i in range(1,J):coeff.append(coeff[-1]*F(4*i-7,4*i))
    def filtered(i):
        b=basis(i)
        p=[sum(v*F(comb(k,l-(i-k)//2),2**k) for k,v in enumerate(b) if v and 0<=l-(i-k)//2<=k) for l in range(i+1)]
        return mul(coeff,p)[:J]
    V=[filtered(i) for i in range(n)]
    ids=[(i,j) for i in range(n) for j in range(n) if i+j<=n+J]
    count=0
    for i,j in ids:
        for k,l in ids:
            if i+j+k+l<=2*n or (i+k)%2 or (j+l)%2:continue
            f=mul(basis(i),basis(k));g=mul(basis(j),basis(l))
            lhs=sum(u*v*moment(a,b) for a,u in enumerate(f) for b,v in enumerate(g) if u*v)
            R=mul(V[i],V[k]);S=mul(V[j],V[l])
            rhs=4*sum(u*v*N((i+k-n+1)//2-a,(j+l-n+1)//2-b) for a,u in enumerate(R) for b,v in enumerate(S) if (i+j+k+l)//2-a-b>n)
            assert lhs==rhs
            count+=1
    print('PASS',n,J,equations,'equations and',count,'Gram entries')
run(4,4)
run(6,5)
