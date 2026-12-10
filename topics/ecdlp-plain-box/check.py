from collections import Counter
from math import isqrt
import json
for p in (43,67,101,127):
    ys=[[] for _ in range(p)]
    for y in range(p):ys[y*y%p].append(y)
    X=isqrt(p)
    data=[]
    for a in range(p):
        for b in range(p):
            if (4*a**3+27*b*b)%p==0:continue
            F=[(x,y) for x in range(1,X+1) for y in ys[(x**3+a*x+b)%p]]
            c=Counter()
            for x,y in F:
                for u,v in F:
                    if x>=u:continue
                    t=(v-y)*pow(u-x,-1,p)%p
                    z=(t*t-x-u)%p
                    w=(t*(x-z)-y)%p
                    assert (w*w-z**3-a*z-b)%p==0
                    c[z,w]+=1
            pairs=sum(c.values())
            assert 2*pairs==len(F)**2-sum(t*t for t in Counter(x for x,y in F).values())
            data.append([a,b,len(F),pairs,len(c),sum(v*v for v in c.values())])
    assert len(data)==p*(p-1)
    eligible=[r for r in data if r[2]>=X]
    print(p,X,len(data),sum(r[4]==0 for r in data),min(eligible,key=lambda r:r[4]),min(eligible,key=lambda r:r[4]/r[3]))
    json.dump(data,open(str(p)+'.json','w'))
