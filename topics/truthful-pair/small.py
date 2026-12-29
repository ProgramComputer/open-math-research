from fractions import Fraction as Q

for n in range(3,6):
    hi,lo=(n+1)//2,n//2
    bound=1+Q(hi*lo-n,hi*hi+lo*lo)
    worst=Q(0)
    total=0
    for c in range(1,n+1):
        for a in range(n-c+1):
            b=n-c-a
            U,V,Z=4*a*(a+2*c),4*b*(b+2*c),3*c*(n+4*c+4)
            W=U+V+Z
            A=Q(a+c-1,a+c)
            B=Q(b+c-1,b+c)
            cols=[
              U*Q(n+c-1,a or 1)+V*A,
              V*Q(n+c-1,b or 1)+U*B,
              V*A+Z*Q(4*c-4+3*a+b,4*c),
              U*B+Z*Q(4*c-4+a+3*b,4*c)
            ]
            total+=1
            for v in cols:
                assert v<=W*bound
                if v/W>worst:
                    worst=v/W
                    at=a,b,c
    print(n,total,worst,at,bound)
