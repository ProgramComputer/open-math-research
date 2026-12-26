"""Rational scalar checks for the horizontal proof. Run python3 -B scalar.py."""
from fractions import Fraction as F
from math import isqrt

def d(n): return F(n,1000)
def low(a): return F(isqrt(a.numerator*10**16//a.denominator),10**8)
def rt(a): return low(a)+F(1,10**8)
def v32(a): return a*low(a)

def mixed():
    # Uniform bounds over u. The direct joint estimate is needed above 1/2.
    v=d(866)
    for j in range(0,1000):
        u0=d(j)
        u=d(j+1)
        s1=d(690)
        if u0>=d(100):
            s1=min(s1,(d(78)+d(12)/u0)/low(u0))
        s1+=min(d(233)+d(978)*u,d(405)+d(410)*u)
        s2=d(765)*(u+d(6))+d(26)
        assert s1<= (d(1030) if u0<d(400) else d(910))
        if j>=150 and j<400: assert s1<=d(790)
        if u<=d(500):
            assert s1/v+s2/v32(v)<d(1400)
        else:
            A=d(820)*d(1006)+d(30)/u0
            x=u/v32(v)+d(40)/low(u0)
            y=d(1001)/low(u0)
            assert A*rt(x*x+y*y)<d(1410)
    print("mixed estimates passed")

def horizontal(r,a,b,lo,hi,case):
    v=low(1-r*r)
    # h mesh of width .002. Use the upper endpoint only for the mixed loss.
    cells=[]
    for i in range(lo,hi,2):
        h0=d(i)
        h1=d(i+2)
        cells.append((h0,h1,rt(1-h0*h0)))
    if case==0: us=[0,150,400]
    elif case==1: us=[400,1000]
    else: us=list(range(400,960,10))+list(range(960,1000,2))+[1000]
    tight=F(1)
    for j,k in zip(us,us[1:]):
        u0=d(j);u=d(k)
        s=rt(1-u0*u0)
        z1=u*rt(u)
        z2=d(637)*rt(u)
        loss=d(12) if j<720 else F(0)
        s1=d(910)
        if case==0:
            s1=d(1030 if j==0 else 790)
            s2=d(337)
        elif case==1:
            s2=d(796)
        else:
            T=s/u0
            s2=d(110)+d(850)*r+d(1054)*(d(24)*T/(1-T/16)**8+F(36,10000)+(d(100)+d(260)*T)/257)
            z2=z1*d(637)*(s**3/(3*u0**2)+d(2510)*r*r*s)
            s1=min(s1,(d(820)*d(1006)+d(30)/u0)/low(u0))
        loss+=s2/v32(v)
        s1=s1/v+d(80)*min(s*z1,d(500))
        z1*=d(1003)/v32(v)
        z2*=d(1003)/v32(v)
        for h0,h1,c in cells:
            end=min(b,h1/d(360)) if case==2 and j>=850 else b
            if end<a:continue
            for rho in a,end:
                m=(1+rho)/2
                x=rho*c*z1
                y=rho*c*z2+m*s1*(h1+d(1))
                margin=d(999)+d(987)*rho*h0*h0-m*loss-rt(x*x+y*y)
                if margin<tight:
                    tight=margin
                    at=(j,k,h0,rho)
    print(case,r,at,float(tight))
    assert tight>d(1)

if __name__=="__main__":
    mixed()
    horizontal(d(100),F(0),F(1),0,1000,0)
    horizontal(d(100),F(0),d(200),0,1000,1)
    horizontal(d(100),d(200),F(1),550,1000,2)
    horizontal(d(45),d(200),d(800),0,550,2)
    horizontal(d(17),d(800),F(1),0,550,2)
