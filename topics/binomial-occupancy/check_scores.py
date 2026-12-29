"""Exact rational checks for the companion-case deletion obstruction."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def upper(I, x):
    assert len(I) == len(x) and min(x) > 0 and prod(x) == 1
    return prod((1 + t)**d for d,t in zip(I, x))


def lower(I, a, b):
    # exp(b*sum_i f_{d_i}(a/b))
    assert 0 < a < b * min(I)
    return prod(F((d*b)**(d*b), a**a*(d*b-a)**(d*b-a)) for d in I)


def bound(I):
    if len(I) == 1:
        w = F(2**I[0])
    elif len(I) == 2:
        a,b = I
        w = F((a+b)**(a+b),a**a*b**b)
    elif I == (2,3,6):
        w = upper(I, (3,1,F(1,3)))
        assert w**2 == lower(I,3,2)
    elif I == (1,2,3):
        w = upper(I, (4,F(2,3),F(3,8)))
        assert lower(I,4,5) > 36**5 and w < 37
        return F(36), F(37)
    elif I == (1,2,3,6):
        return F(1), upper(I, (16,1,F(1,2),F(1,8)))
    elif I == (1,2,6):
        return F(1), upper(I, (8,1,F(1,8)))
    else: raise ValueError(I)
    return w,w


def table(d):
    n=len(d)
    vals=[(F(1),F(1))]
    for k in range(1,n+1):
        rows=[]
        for cuts in combinations(range(n), k):
            spans=[d[i:j] for i,j in zip(cuts, cuts[1:]+(n,))]
            rows.append(tuple(prod(b) for b in zip(*(bound(I) for I in spans))))
        vals.append(tuple(map(max,zip(*rows))))
    print(d,vals)
    slope=[(b[0]/a[1],b[1]/a[0]) for a,b in zip(vals,vals[1:])]
    assert all(lo>hi for (lo,_),(_,hi) in zip(slope,slope[1:]))
    return vals,slope


def direct(d):
    p = [0]*(len(d)+1)
    for a in product(*(range(m+1) for m in d)):
        p[len(set(a)-{0})]+=prod(comb(m,k) for m,k in zip(d,a))
    return p


def signs(d,points):
    p = direct(d)
    print(d,p)
    assert len(points)==len(d)+1
    for j,v in enumerate(points):
        assert (-1)**(len(d)-j)*sum(a*v**i for i,a in enumerate(p))>0


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    a,s = table((1,2,3,6))
    b,t = table((1,2,6))
    assert s[1][1] < t[1][0]
    assert F(2**2)*F(10,9)**10*9 < 2**10
    u=-F(218,10000)
    signs((3,8,11,17),[-1,-F(1,4),-F(1,10),u,0])
    signs((3,8,17),[-1,u,-F(1,1000),0])
    print("PASS")


if __name__=="__main__":
    main()
