"""Exhaustive full service words at discount 1/2. Use integer units of 1/2048."""
from itertools import combinations
from collections import Counter
from fractions import Fraction
def schedules():
    slots=set(range(12))
    for a in combinations(slots,3):
        for c in combinations(slots-set(a),4):
            u,v,w=3,1,1
            word=""
            cost=0
            for i in range(12):
                x='A' if i in a else 'C' if i in c else 'B'
                if not {'A':u,'C':v,'B':w}[x]:break
                cost+=(u+23*v+w+(0 if word.endswith(x) else 13 if x=='B' else 1))<<(11-i)
                word+=x
                u-=x=='A'
                v+=(x=='A')-(x=='C')
                w+=(x=='C')-(x=='B')
            else:
                assert (u,v,w)==(0,0,0)
                yield cost,word
if __name__=='__main__':
    s=sorted(schedules())
    print(len(s),s[:5], Fraction(s[0][0],2048))
    w=s[0][1]
    for m in range(12):
        p=w[:m]
        print(p or '-', {a:min(c for c,q in s if q.startswith(p+a)) for a in "ACB" if any(q.startswith(p+a) for c,q in s)})
    assert w=='CBBACACACBBB' and s[0][0]<s[1][0]
