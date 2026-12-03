#!/usr/bin/env python3
"""Scout finite phase entrances for the repository occupation cost bounds."""
import argparse
import json
from collections import Counter, defaultdict
from functools import cache
from math import asin, ceil, factorial, floor, isqrt, pi, sqrt
from pathlib import Path

FIRST_OMITTED = 33
POLES = tuple(range(2 - FIRST_OMITTED, FIRST_OMITTED, 2))


def cost(lo, hi, k, end, a):
    e = min(16, (k-1)//2)
    load = max(1.2, lo*a*a/end)
    angle = max(a, sqrt(load*k/hi))
    first = 1-1/k
    if (FIRST_OMITTED**2+1)*load*first < 2*e*hi:
        return float('-inf'), load, angle
    @cache
    def radial(pole, length):
        return (1+(pole*pole-1)*load*length/(2*e*hi))**(-e)
    tail = 2*FIRST_OMITTED**3*radial(FIRST_OMITTED,first)
    uniform_gap = (sum(radial(p,first) for p in POLES)+tail)/2
    total = 2.75*uniform_gap/angle
    if total >= 16:
        return float('-inf'), load, angle
    product = (1-total/16)**(-16)
    def gap(p, length):
        return tail/2+sum(radial(s,length)/abs(s-p) for s in POLES if s!=p)
    def atom(star):
        return max(hi/load*star*(star/angle)**(h-1)/factorial(h)
                   for h in range(floor(lo),floor(hi)+1))
    def reg(x):
        return 1/(2*factorial(floor(x))) if x>=2 else 1/x
    def mass(b):
        if b==4:
            return 1
        if b<=8:
            return 1/((b-1)/4-1/k)-4/b+(1/(4*k) if b==8 else 0)
        return (1/4+1/k)/(2*factorial((b-1)//4))
    last = floor(5*(hi-1+1/k))
    marked_last = floor(5*(hi-2+1/k))
    prob = 4/7 if k>=100 else 0.59 if k>=22 else 0.61
    costs = [0,tail*product,tail*product/angle,
             tail*uniform_gap*product/angle**2,tail*atom(uniform_gap)]
    lengths=[max(1,(b-1)/4)-1/k for b in range(4,last+1)]
    for p in range(1,FIRST_OMITTED,2):
        liner=[0.0]*4+[mass(b)*gap(p,length)/angle for b,length in enumerate(lengths,4)]
        exp=[1.]
        for b in range(1,last+1):
            exp.append(sum(j*liner[j]*exp[b-j] for j in range(4,b+1))/b)
        for b,v in enumerate(exp):
            m=2*v
            residual=max(1,lo-b/4)
            weight=max(prob,1/residual)
            r=radial(p,residual if b else hi)
            if p==1 and b:
                costs[0]+=m*weight
            if p>1:
                costs[1]+=m*p*r*weight
            costs[2]+=m*reg(residual)*r/angle
            if b<=marked_last:
                forced=max(1,lo-1-b/4)
                costs[3]+=m*radial(p,1)*reg(forced)*gap(p,forced-1/k)/angle**2
        costs[4]+=2*radial(p,1)*atom(gap(p,first))
    return (1 if lo<3 else 1.094)-sum(costs), load, angle


def options(n, k, limit):
    if n<3*k:
        if n+1==3*k:
            yield (3-1/limit,3)
        return
    for d in ((4,8,16) if limit<30 else (1,4,8)):
        tick=n*d//k
        if tick<3*d:
            continue
        yield tick/d,(tick+1)/d
        if n*d==tick*k and tick>3*d:
            yield (tick-1)/d,tick/d


def find(rows):
    jobs = defaultdict(set)
    for k,n in rows:
        if k<13 or n+1<3*k or n>20*k:
            continue
        for step in (5,):
            base=max(13,k//step*step)
            end=min(83,base+step-1)
            for lo,hi in options(n,k,base):
                jobs[(lo,hi,base,end)].add((k,n))
    best={}
    print('jobs',len(jobs),'eligible',len(set().union(*jobs.values())),flush=True)
    for index,((lo,hi,base,end), pairs) in enumerate(sorted(jobs.items())):
        low,high=0,min(20,end-1)
        while low<high:
            a=(low+high)//2
            m,load,angle=cost(lo,hi,base,end,a)
            if m>0.0001:
                high=a
            else:
                low=a+1
        m,load,angle=cost(lo,hi,base,end,low)
        if m<=0.0001:
            continue
        for k,n in pairs:
            s=max(sqrt(load/n),angle/k)
            if s>=1:
                continue
            rank=max(isqrt(49*n)//20+1,ceil(n*asin(s)/pi))
            if rank>=n//2 or 7*rank>n:
                continue
            key=(k,n)
            info=(rank,lo,hi,base,end,low,m)
            if key not in best or info<best[key]:
                best[key]=info
        if (index+1)%200==0:
            print(index+1,'candidate pairs',len(best),flush=True)
    return best


if __name__=='__main__':
    rows=[(k,n) for n in range(38,251) for k in range(13,n//2+1)
          if n+1>=3*k and n<=20*k]
    by_size=Counter('below144' if n<144 else 'above143' for k,n in rows)
    by_aspect=Counter((n//k if n<=20*k else 21) for k,n in rows if n>=144)
    print('by size',dict(by_size),'by integer aspect for n>=144',sorted(by_aspect.items()),flush=True)
    best=find(rows)
    w=sum(n//2-t[0] for (k,n),t in best.items())
    lower=sum(t[0]-(1+isqrt(49*n)//20) for (k,n),t in best.items())
    h=sum(isqrt(49*n)//20 for k,n in best)
    print('pairs',len(best),'analytic windows',w,'signed phase windows',lower,'exterior',h,flush=True)
    print('below144',sum(n<144 for k,n in best),'below144 analytic windows',sum(n//2-t[0] for (k,n),t in best.items() if n<144),flush=True)
    print('entrances',sorted(Counter(t[0] for t in best.values()).items()),flush=True)
    print('best slabs',len(set(t[1:6] for t in best.values())),flush=True)
    out=[[k,n,*t] for (k,n),t in sorted(best.items())]
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    args.output.write_text(json.dumps(out,indent=1))
