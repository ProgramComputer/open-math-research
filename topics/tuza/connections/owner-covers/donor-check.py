"""Exact charge and omission bounds with repeated ordinary requests."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement

q = F(5,72)


def unit(A):
    p = [F(1,2) if s=='H' else 1-F(3,4)**g for s,g in A]
    h = sum(s=='H' for s,g in A)
    d = sum(s=='D' for s,g in A)
    x,y,z = p
    C = x*y + x*z + y*z - 2*x*y*z
    W = sum(p[i] * (1-p[i-1]*p[i-2] if h==0 and d==1
                      else 1-(p[i-1]+p[i-2])/2)
            for i in range(3) if A[i][0]=='D')
    return h,d,F(h,6)+sum(q*g for s,g in A if s!='H')-C+W/4-F(d,18)


def main():
    types = [('H',1),('O',0)]+[(s,g) for s in ('O','D') for g in range(1,17)]
    tests = []
    for A in combinations_with_replacement(types,3):
        if ('H',1) in A and max(g for s,g in A)>1:
            continue
        if sum(g for s,g in A)>16 or ('D' not in [s for s,g in A]):
            continue
        tests.append(unit(A))
    assert 17*q>=1+F(3,18)
    for h in range(3):
        for d in range(1,4-h):
            rows = [v for a,b,v in tests if (a,b)==(h,d)]
            print('unit',h,d,len(rows),min(rows))
            assert min(rows)>=0

    assert F(15,18)+F(1,18)>1-F(11,72)-F(3,4)**11
    assert 1-F(12,72)-F(3,4)**12<=1-F(11,72)-F(3,4)**11
    assert 1-F(10,72)-F(3,4)**10<=1-F(11,72)-F(3,4)**11
    assert F(95,128)+F(2,18)>1-F(11,72)-F(3,4)**11
    checks = []
    for h in range(1,19):
        for j in range(1,15):
            n = min(h,4)
            K = j*n//h
            p = [F(1,4*2**((K+i)//n)) for i in range(n)]
            B = sum(p)-sum(u*v for u,v in combinations(p,2))
            M = [0,F(1,4),F(7,16),F(9,16),F(43,64),F(95,128)][min(5,max(0,h-j))]
            d = 1 if j<=h else 2
            if (h,j)==(2,2):
                # If two slots are present the general B works.
                # If just one, both preferred positions have one
                # demand and can be omitted simultaneously.
                assert B+F(j+2,18)>=1-F(h,72)-F(3,4)**h
                B=F(1,4)
            checks.append((max(M,B)+F(j+d,18)-1+F(h,72)+F(3,4)**h,h,j))
    print('labels',len(checks),min(checks))
    assert min(checks)[0]>=0


if __name__=='__main__':
    main()
