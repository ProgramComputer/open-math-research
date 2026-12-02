"""Rational bounds for height and aspect boxes in the three-cycle calculation."""
from collections import Counter
from fractions import Fraction as Q
from math import ceil, floor, isqrt
from check import SCALE, budget, certificate, upper


def box(N, lower, upper_ratio, grid=240):
    eps=Q(1,N)
    reciprocal=Q(isqrt((5*SCALE**2)//(6*N))+1,SCALE)
    def kernel(y, weighted=False):
        return budget(floor(96*y), weighted)
    def loss(a,b,v):
        e=Q(1,2)+a+b+a*b
        return min((2*e+v)**2/8,Q(1,8)+(1+a)*(1+b)*(1+v)-1)
    # Reflect s about n/2 and use n/(s(n-s)) >= 4/n.
    harmonic=2*(1-2*upper_ratio)
    stored=Q(3,5)*(harmonic-reciprocal/lower)
    err=tr=boundary=Q(0)
    for j in range(floor(grid*lower),ceil(grid*(1-lower+2*eps))):
        start=Q(j,grid); end=Q(j+1,grid)
        a=max(lower,start-eps); t=kernel(a)
        v=kernel(max(lower,1-end),True)
        err+=upper(Q(5,4)*(t*t+v*v+Q(2,5)*t*v)/(grid*a))
        if start < 1-2*lower+2*eps:
            b=max(lower,1-upper_ratio-end)
            boundary+=upper(2*(1+t)*(1+kernel(b))*(1+kernel(lower))/(grid*a*b))
        for h in range(floor(grid*lower),ceil(grid*(1-lower+2*eps-start))):
            b=max(lower,Q(h,grid)-eps); t2=kernel(b)
            v2=kernel(max(lower,1-end-Q(h+1,grid)),True)
            tr+=upper(2*loss(t,t2,v2)/(grid**2*a*b))
    boundary+=2*((1+kernel(lower))*(1+kernel(1-upper_ratio))-Q(1,4))/(1-upper_ratio)
    boundary+=4*(1+kernel(lower))**4/(3*lower**3*N**2)
    return 1-kernel(Q(1),True)+stored-err-tr-reciprocal*boundary


if __name__=='__main__':
    counts=Counter(); worst=None
    for N,nextN in [(251,300),(300,400),(400,500),(500,None)]:
        # k/n lies in (1/4,81/240) since 3k−1≤n≤4k−1 and n≥251.
        for i in range(60,81):
            lower=Q(i,240);upper_ratio=Q(i+1,240)
            margin=box(N,lower,upper_ratio)
            if margin>0:
                counts['positive_boxes']+=1
                print(N,i,'box',floor(margin*10**6),flush=True)
            else:
                if nextN is None:
                    raise ValueError(f'Uncovered infinite range at {N=}, {i=}')
                counts['boxes_split_into_pairs']+=1
                for n in range(N,nextN):
                    for k in range(max(n//4+1,ceil(n*lower)),min((n+1)//3,ceil(n*upper_ratio)-1)+1):
                        m=certificate(n,k)
                        if m<=0: raise ValueError(f'Failed at {n=}, {k=}: {m}')
                        counts['direct_pairs']+=1
                        val=(m,n,k)
                        if worst is None or val<worst: worst=val
    print(dict(counts), 'least direct margin in millionths, n, k:',floor(worst[0]*10**6),*worst[1:])
