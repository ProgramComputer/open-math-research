"""Verify the short certificate by integer arithmetic. Run without -O."""
from check import N,A,B,G,L,slack,verify_lower
from itertools import product
from math import comb

def coeffs(w):
    # In ascending powers of y, P(y,w) = 64 slack((w+11y)/4, y, 0, 2).
    return [2653917*w**3+17181840*w**2+136470864*w,
            38550417*w**2+212893216*w+625081520,
            -1700953*w-12086704,
            60011]

def shift(p,b):
    return [sum(comb(i,j)*b**(i-j)*p[i] for i in range(j,len(p))) for j in range(len(p))]

def square_test(a,b,c):
    assert a>0 and 4*a*c>b*b

def verify():
    assert A-2*G>0 and B-2*G>0 and G>0
    assert B>A>3*G and B>N and L>2*N and L-N==3*(B-A)
    # Polynomial identity tests on a grid one larger than the maximum
    # individual degree in each variable.
    for x,y,z in product(range(4),repeat=3):
        assert slack(x,y,z,0)==(L-N)*x
        assert slack(x,y,z,1)==(B-N)*x*x+(A-B)*x*y+B*y*y+A*x-B*y+(B-A)*z
        d=y-x
        lower=((B-A)*x*(x-1)*(3*x+1)+d*(d-1)*((B+G)*d+B-2*G)
               +2*L*x*x*d+(A+3*B)*x*d*d-2*B*x*d)
        assert slack(x,y,z,2)==lower+z*(B-A)*(2*x+1)+2*(A-3*G)*d*(x-z)
        w=4*x-11*y
        P=sum(v*y**i for i,v in enumerate(coeffs(w)))
        assert 64*slack(x,y,z,2)==P+64*z*(2*(B-3*G)*x-2*(A-3*G)*y+B-A)
    # Pure y term positive for y>0.
    square_test(60011,-12086704,625081520)
    # Very negative w.
    assert 11*(38550417-7*2653917)>=212893216 and 11*17181840>=136470864
    # w >= 0 and small y.
    assert 120*1700953<=212893216
    # w >= 0 and large y.
    for w in range(4):
        e=shift(coeffs(w),120)
        assert e==[2653917*w**3+4643231880*w**2+1189933584*w+120*(60011*120**2-12086704*120+625081520),
                   38550417*w**2-195335504*w+316747760,9517256-1700953*w,60011]
    square_test(9517256,-195335504,4643231880)
    square_test(60011,-1700953,38550417)
    # w in {-10,...,-2}.
    for w in range(-10,-1):
        b=w%4 or 4
        assert b>0 and (b-w)%4==0 and b<=4
        p,q,r,s=shift(coeffs(w),b)
        assert p>=0
        square_test(s,r,q)
        print(w,b,p,q,r,s,4*s*q-r*r)
    # w = -1.
    Q=[1401643,-5164794,60011]
    assert coeffs(-1)==[u-87*v for u,v in zip([0]+Q,Q+[0])]
    assert shift(Q,3)[0]<0 and shift(Q,83)[0]<0 and min(shift(Q,87))>0
    print('short upper certificate passed')
if __name__=='__main__':
    assert __debug__
    verify()
    verify_lower()
