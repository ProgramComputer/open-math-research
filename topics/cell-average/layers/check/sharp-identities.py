"""Independent exact checks of (13), Y_j and the projected convolution.
Run with Python 3.10+ and assertions enabled. Standard library only.
"""
from fractions import Fraction as Q
from math import comb, factorial, prod
from functools import cache


@cache
def c(i):
    return Q(comb(2*i,i),4**i)


@cache
def d(i):
    return (2*i+1)*c(i)


def rising(x,k):
    return prod((x+l for l in range(k)), start=Q(1))


def alpha(k):
    return rising(Q(-1,2),k)/factorial(k)


def legendre(bound):
    # Chebyshev polynomials represented in the Legendre basis.
    old, new = [Q(1)], [Q(0),Q(1)]
    rows=[old,new]
    for s in range(1,bound):
        nxt=[Q(0)]*(s+2)
        for i,v in enumerate(new):
            nxt[i+1]+=2*v*(i+1)/(2*i+1)
            if i:
                nxt[i-1]+=2*v*i/(2*i+1)
        for i,v in enumerate(old):
            nxt[i]-=v
        rows.append(nxt)
        old,new=new,nxt
    count = 0
    for s,row in enumerate(rows):
        if s%2==0:
            assert row[0]==Q(1,1-s*s)
        for k in range((s+1)//2):
            i=s-2*k
            expected=Q(s,i)*rising(i,k)/rising(i+Q(3,2),k)*alpha(k)/(2*c(i))
            assert row[i]==expected,(s,i,k, row[i],expected)
            count+=1
    for h in range(1,31):
        assert sum(alpha(k) for k in range(h))==c(h-1)
        assert sum(alpha(k)*alpha(l) for k in range(h) for l in range(h-k))==int(h==1)
    print('PASS Legendre through s',bound,'with',count,'positive-index coefficients')


@cache
def star(i):
    return tuple(d(p)*d(i-p)/d(i) for p in range(i+1))


def add(row,key,value):
    if value:
        row[key]=row.get(key,0)+value
        if row[key]==0:
            del row[key]


def plus(row,src,weight):
    for key,val in src.items():
        add(row,key,val*weight)


def case(n,J):
    # Y_j and all projected mixed rows. Entries of F are independent variables.
    assert n%2 and n>4*J
    m=(n+1)//2
    b0=1-m
    z=Q((n+1)*(n+2),2)+Q(7,3)

    def H(i):
        return z-Q((i+1)*(i+2),2)

    def weight(i,j):
        return d(i)*d(j)*H(n)*H(0)/(d(n)*H(i)*H(j))

    y={}
    for j in range(2,n,2):
        ratio=weight(n-j,j-2)/weight(n-j,j)
        y[j]=[c(p)*c(j-p)/c(j) for p in range(j+1)]
        actual=list(star(j))
        for p,val in enumerate(star(j-2),1):
            actual[p]-=ratio*val
            y[j][p]+=(2*j+1)*d(j-2)*val/(H(j-2)*d(j))
        assert y[j]==actual

    inv=[rising(Q(-3,2),p)/factorial(p) for p in range(J)]

    def F(A,B):
        if A>=b0 and B>=m and 1<=A+B-1<=J:
            return {(A,B):Q(1)}
        return {}

    @cache
    def N(A,B):
        row={}
        for p in range(J):
            plus(row,F(A-p,B),d(p))
        return row

    @cache
    def M(A,B):
        row={}
        if B>=m and A>=b0 and 1<=A+B-1<=J:
            for p in range(J):
                for q in range(J-p):
                    plus(row,N(A-p,B-q),inv[p]*inv[q])
        return row

    def shifted(row,array,A,B,i,j,coeff_y,scalar):
        for p,x in enumerate(star(i)[:J]):
            for q,v in enumerate(coeff_y[:J-p]):
                a=A-(n-i)//2-p
                b=B+j//2-q
                if b>=m and 1<=a+b-1<=J:
                    plus(row,array(a,b),x*v*scalar)

    @cache
    def unmatched(A,B,i):
        row={}
        if A>=B>=b0 and 1<=A+B-1<=J:
            assert n-1+2*B>2*(A+B-1)
            for j,sign in ((n-i,1),(n-i-2,-1)):
                if j>=0:
                    shifted(row,M,A,B,i,j,star(j),sign*weight(i,j))
        return row

    rows=nonzero=0
    for h in range(1,J+1):
        for B in range(h+2-m,(h+1)//2+1):
            A=h+1-B
            assert m>A>=B>=b0
            for i in range(1,n,2):
                row={}
                for k in range(J):
                    plus(row,unmatched(A,B-k,i),d(k))
                expected={}
                if i<=2*J:
                    shifted(expected,F,A,B,i,n-i,y[n-i],weight(i,n-i))
                assert row==expected,(n,J,h,A,B,i,row,expected)
                rows+=1
                nonzero+=int(bool(row))
    print('PASS n',n,'J',J,'mixed rows',rows,'nonzero',nonzero)


if __name__=='__main__':
    legendre(100)
    for J in [1,2,4,6,8,10]:
        case(4*J+1,J)
