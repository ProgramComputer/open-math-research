from itertools import combinations, product
from fractions import Fraction as F
L=range(4)
R=tuple(combinations(L,2))
for j in range(4):
    k=0
    for B in combinations(R,j):
        I=set().union(*B)
        if len(I)==4: continue
        D=[r for r in R if r in B or len(I.union(r))==4]
        A=set().union(*D)
        s=sum(len(set(x for x,r in zip(w,R) if i in r))==1 and all(x==0 for x,r in zip(w,R) if i in r) for i in set(L)-A for w in product((0,1),repeat=6))
        b=len(D)+F(s,64)
        assert b<=F(1,2)+F(9,4)*j
        k+=1
    print('j',j,'admissible labels',k)
for b in range(1001):
    for p in range((12*b+16)//17,3*b//4+1):
        for c in range(b//4+1):
            u=b-4*c
            x=b-p-c
            if 3*x<u: continue
            a=(u+2)//3
            assert 8*p+2*c+12*a+27*(x-a)<=8*b
print('arithmetic through packing number 1000 passed')
