from fractions import Fraction as Q
from itertools import combinations_with_replacement
from functools import lru_cache
from math import factorial
half=Q(1,2)
laws=[
 (3, (0,)),
 (2, (3,)),
 (0, (0,1)),
 (5, (1,)),
 (2, (half,)),
 (1, (0,half,1,2)),
 (3, (0,0,1)),
 (5, (0,2,2)),
 (9, (0,1,2,2)),
 (4, (Q(1,4), Q(3,4), Q(3,4))),
 (2, (Q(1,4),Q(5,4)))]
w=[Q(v*sum(s<=1 for s in l),len(l)) for v,l in laws]
m=[Q(sum(min(s,1) for s in l),len(l)) for v,l in laws]
@lru_cache(None)
def adaptive(items,r,v):
    act=v
    for j,i in enumerate(items):
        rest=items[:j]+items[j+1:]
        x,l=laws[i]
        q=sum((adaptive(rest,r-s,v+x) for s in l if s<=r),Q(0))/len(l)
        act=max(act,q)
    return act
@lru_cache(None)
def fixed(items,r,v):
    if not items:return v
    i=items[0]
    x,l=laws[i]
    return sum((fixed(items[1:],r-s,v+x) for s in l if s<=r),Q(0))/len(l)
def lp(items,cap):
    best=Q(0)
    for b in range(2**len(items)):
        room=cap-sum(m[i] for j,i in enumerate(items) if (b>>j)%2)
        if room<0:continue
        gain=sum(w[i] for j,i in enumerate(items) if (b>>j)%2)
        best=max(best,gain)
        for j,i in enumerate(items):
            if not (b>>j)%2 and room<m[i]:
                best=max(best,gain+room*w[i]/m[i])
    return best
def score(items):
    cost=sum(m[i] for i in items)
    value=sum(w[i] for i in items)
    return value if len(items)==1 else value*(1-cost)
upper=1+sum(Q((-1)**j,factorial(j)) for j in range(9))
lower=upper-Q(1,factorial(9))
sqrt5ub=Q(223607,100000)
assert sqrt5ub**2>5 and upper*(2+sqrt5ub)<Q(5795,1000)
nt=0
for n in range(6):
    for items in combinations_with_replacement(range(len(laws)),n):
        opt=adaptive(items,Q(1),Q(0))
        budget=lp(items,Q(1))
        assert opt<=lp(items,lower)<=lower*budget
        ordered=tuple(sorted(items,key=lambda i:(m[i]==0,w[i]/m[i] if m[i] else 0),reverse=True))
        L=max(x for x in range(n+1) if sum(m[i] for i in ordered[:x])<=half)
        seqs=[ordered[:L],ordered[L:L+1],ordered[:L+1]]
        chosen=max(seqs,key=score)
        assert fixed(chosen,Q(1),Q(0))>=score(chosen)
        assert (2+sqrt5ub)*score(chosen)>=budget
        assert Q(5795,1000)*score(chosen)>=opt
        nt+=1
print('exact mixed cases:',nt)
