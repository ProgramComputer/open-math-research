"""Exact verification by seven two-entry transforms. Use Python 3.8 or newer."""
from pathlib import Path
from fractions import Fraction

def mix(values, step, m, n):
    # Apply [[n-m,m],[m,n-m]] to pairs of entries along one binary coordinate.
    out = values.copy()
    for i in range(128):
        if i & step == 0:
            x,y = values[i],values[i+step]
            out[i] = (n-m)*x + m*y
            out[i+step] = m*x + (n-m)*y
    return out

def evaluate(values,ages):
    scale=1
    v=values
    for j,k in enumerate(ages):
        num=1000**k+(-998)**k
        den=2*1000**k
        v=mix(v,64>>j,num,den)
        scale*=den
    return Fraction(v[0],scale)

def verify():
    c,g,*h=map(int,Path(__file__).with_name('certificate.txt').read_text().split())
    assert c>0 and len(h)==128 and h[0]==0 and 0<=min(h)<=max(h)<40*c
    # B[x] = 1000^7 E[h(Y)|X=x] with channel order unchanged.
    B=h
    for j in range(7):
        B=mix(B,1<<j,999,1000)
    d=1000**7
    for i in range(128):
        a,tail=divmod(i,64)
        r=int(format(tail,'06b')[::-1],2)
        assert 4*d*(g+h[i])==3*a*d*c+(4-3*a)*B[64*a+r]+3*a*B[2*r+a]
    ages=[2,4,6,8,10,12,1]
    delta=(evaluate(h,[4,2]+ages[2:])-evaluate(h,ages))/c
    assert Fraction(1,15000)<delta<Fraction(1,14000)
    assert Fraction(59482255,10**8)<Fraction(g,c)<Fraction(59482256,10**8)
    print("Passed all 128 exact identities. Gain in (0.59482255,0.59482256).")
    print("Swap improvement in (1/15000,1/14000).")
if __name__=='__main__':
    verify()
