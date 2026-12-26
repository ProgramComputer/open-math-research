"""Exact coefficient tests for the growing-layer identities on arbitrary high moments.

The independent construction uses Gram-Schmidt in the cosine basis. All high
even-even Chebyshev moments are treated as separate formal variables. We do
not assume symmetry under exchange. Run with Python 3.10+ and assertions.
"""
from fractions import Fraction as F
from functools import cache
from math import comb


def add_to(dct, key, value):
    if value:
        new = dct.get(key, 0) + value
        if new:
            dct[key] = new
        else:
            dct.pop(key, None)


def scale(poly, c):
    return {a:v*c for a,v in poly.items() if v*c}


def cos_product(left, right):
    # Direct cosine product, keeping both output frequencies even at zero.
    result = {}
    for a,u in left.items():
        for b,v in right.items():
            add_to(result, a+b, u*v*F(1,2))
            add_to(result, abs(a-b), u*v*F(1,2))
    return result


def avg(a):
    return F(0) if a%2 else F(1,1-a*a)


def d(i):
    return F((2*i+1)*comb(2*i,i),4**i)


@cache
def star(i):
    return [d(p)*d(i-p)/d(i) for p in range(i+1)]


def case(n,J,delta):
    assert n%2==1 and 1<=J<=n-1
    m=(n+1)//2
    z=F(m*(2*m+1))+delta
    def H(i):
        return z-F((i+1)*(i+2),2)
    def mu(poly):
        return sum(v*(avg(i)-(1/z if i%2==0 else 0)) for i,v in poly.items())

    # Orthogonalize T_i in the actual univariate pairing. No use of the
    # Legendre expansion for q or the column formula in the draft.
    basis=[]
    norms=[]
    for i in range(n+1):
        t={i:F(1)}
        for j in range(i):
            u=mu(cos_product(t,basis[j]))/norms[j]
            for a,coeff in basis[j].items():
                add_to(t,a,-u*coeff)
        basis.append(t)
        norms.append(mu(cos_product(t,t)))
        assert norms[i]>0
        assert sum(t.values())**2/norms[i]==(2*i+1)*z*z/(H(i)*H(i-2))
    kernel={}
    for i in range(1,n+1,2):
        for j in range(0,n-i+1,2):
            coeff=sum(basis[i].values())*sum(basis[j].values())/(norms[i]*norms[j])
            for a,x in basis[i].items():
                for b,y in basis[j].items():
                    add_to(kernel,(a,b),coeff*x*y)
    corner=1/sum(kernel.values())
    kernel=scale(kernel,H(n)*H(0)/(z*z*d(n)))
    def L(a,b):
        if a%2 or b%2:
            return F(0)
        return (avg(a)-1/z)*(avg(b)-1/z)-corner

    def multiplied(s,r):
        out={}
        for (i,j),val in kernel.items():
            for a in (s+i,abs(s-i)):
                for b in (r+j,abs(r-j)):
                    add_to(out,(a,b),val/4)
        return out

    for s in range(1,n+1,2):
        for r in range(0,n-s+1,2):
            assert sum(L(a,b)*v for (a,b),v in multiplied(s,r).items())==0

    # A variable labelled (a,b) is the unweighted high moment of T_a T_b.
    def add_M(out,A,B,value):
        a=n-1+2*A
        b=n-1+2*B
        if min(a,b)>=0 and 2*n<a+b<=2*n+2*J:
            add_to(out,(a,b),value/(2 if a*b==0 else 1))

    eqns = reflected = axes = 0
    for h in range(1,J+1):
        for B in range(1-m,(h+1)//2+1):
            A=h+1-B
            s,r=2*A-1,n-1+2*B
            fac=F(1,2) if r==0 else F(1)
            direct={(a,b):fac*v for (a,b),v in multiplied(s,r).items() if a+b>2*n}
            shifted={}
            for p,u in enumerate(star(n)):
                add_M(shifted,A-p,B,u)
            for i in range(1,n,2):
                for j in range(0,n-i+1,2):
                    if n-i-j not in (0,2):
                        continue
                    w=(-1)**((n-i-j)//2)*d(i)*d(j)*H(n)*H(0)/(d(n)*H(i)*H(j))
                    for b0 in (B,2-2*m-B):
                        for p,x in enumerate(star(i)):
                            for l,y in enumerate(star(j)):
                                x1=A-(n-i)//2-p
                                y1=b0+j//2-l
                                if r and b0!=B and x1+y1>=2 and min(x1,y1)>=1-m:
                                    reflected+=1
                                add_M(shifted,x1,y1,fac*w*x*y)
            assert shifted==direct,(n,J,A,B)
            axes+=int(any(a*b==0 for a,b in direct))
            eqns+=1

    # K stores the coefficient vector of a filtered high moment.
    @cache
    def kernel_row(x,y):
        if x%2 or y%2:
            return {}
        A=(x-n+1)//2
        B=(y-n+1)//2
        h=A+B-1
        if max(A,B)>=m or h<1 or h>J:
            return {}
        row={}
        for p in range(h):
            for l in range(h-p):
                add_M(row,A-p,B-l,d(p)*d(l))
        return row

    # Filter both signs of each cosine frequency and retain negative V rows.
    filt=[F(1)]
    for p in range(1,J):
        filt.append(filt[-1]*(p-1-F(3,4))/p)
    def column(i):
        out={}
        for a,c in basis[i].items():
            signlist=[a,-a] if a else [0]
            for k in signlist:
                for p in range(J):
                    r=k-2*p
                    if i-r<2*J:
                        add_to(out,r,filt[p]*c/len(signlist))
        return out
    V=[column(i) for i in range(n)]

    @cache
    def paired(i,k):
        out={}
        for r,u in V[i].items():
            for s,v in V[k].items():
                add_to(out,r+s,u*v)
        return out

    @cache
    def prod(i,k):
        return cos_product(basis[i],basis[k])

    entries=nonzero=0
    ids=[(i,j) for i in range(n) for j in range(n) if i+j<=n+J]
    for i,j in ids:
        for k,l in ids:
            if i+j+k+l<=2*n:
                continue
            direct={(a,b):u*v for a,u in prod(i,k).items() for b,v in prod(j,l).items()
                    if a%2==b%2==0 and a+b>2*n}
            via_K={}
            for x,c in paired(i,k).items():
                for y,e in paired(j,l).items():
                    for label,coef in kernel_row(x,y).items():
                        add_to(via_K,label,4*c*e*coef)
            assert direct==via_K,(n,J,i,j,k,l)
            entries+=1
            nonzero+=int(bool(direct))
    print('PASS n',n,'J',J,'equations',eqns,'axis rows',axes,
          'reflected terms at r>0',reflected,'ordered Gram pairs',entries,'nonzero',nonzero)


if __name__=='__main__':
    for n,J,delta in [(3,1,F(1)),(5,3,F(3,2)),(7,4,F(2)),(11,5,F(2)),(13,8,F(31,10))]:
        case(n,J,delta)
