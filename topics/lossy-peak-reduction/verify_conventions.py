"""Exact comparisons for the two alternative storage conventions. Python 3.9+."""
from fractions import Fraction as Q
from itertools import combinations, product

def H(n):
    return sum(Q(1, i) for i in range(1, n+1))

def F(t, r):
    return max(t, r*t)

def mu(block, B, r):
    # Try every assignment of the positive and negative slopes; confirm the
    # defining equality itself. Strict monotonicity guarantees uniqueness.
    for w in product((r, Q(1)), repeat=len(block)):
        u = (sum(x*a for x,a in zip(block,w))-B)/sum(w)
        if sum(F(x-u,r) for x in block)==B:
            return u
    raise AssertionError("generalized average missing")

def run(ds, B, r, alg, raw=False, exclusive=False):
    """The correction raises the actual request iff the intended discharge is infeasible."""
    d=tuple(map(Q,ds))
    D,n=max(d),len(d)
    levels=[Q(B)]
    starts,targets,requests,forced=[],[],[],[]
    for i,x in enumerate(d):
        b=levels[-1]
        s=max((j for j in range(i if exclusive else i+1) if levels[j]==B), default=0)
        if alg=='2.a':
            z=max(mu(d[a:c],B,r) for a,c in combinations(range(i+2),2))
            t=D-(D-z)/H(n)
        else:
            assert alg=='2.b'
            z=mu(d[s:i+1],B,r)
            t=D-(D-z)/H(n-s)
        assert t>0
        if t>x:
            c=min(t-x,(B-b) if raw else (B-b)/r)
            new=b+r*c
            request=x+c
        else:
            debit=min(x-t,b)
            new=b-debit
            request=x-debit
            if x-t>b:
                forced.append(i+1)
        assert 0<=new<=B and x-request<=b and request<=D
        starts.append(s+1)
        targets.append(t)
        requests.append(request)
        levels.append(new)
    def numbers(xs): return ', '.join(map(str,xs))
    print(alg,'raw' if raw else 'net','strict' if exclusive else 'inclusive')
    print('  s',numbers(starts),'  T',numbers(targets))
    print('  b',numbers(levels),'  grid',numbers(requests),' forced',forced)
    return levels, requests, forced

def offline(ds, B, r, requests):
    """These schedules do not charge, hence meet both conventions."""
    b=Q(B)
    for x,g in zip(ds,requests):
        assert 0<=g<=x
        b-=F(x-g,r)
        assert 0<=b<=B
    assert len(requests)==len(ds) and max(requests)<max(ds)

def check(ds, B, r, requests, alg, expected, raw=False, exclusive=False, saving=0):
    offline(ds,B,r,requests)
    levels, drawn, forced=run(ds,B,r,alg,raw,exclusive)
    assert levels==expected
    assert forced==[len(ds)] and max(drawn)==max(ds)-saving
    assert H(len(ds))*(max(ds)-max(drawn)) < max(ds)-max(requests)
    good_levels,good_drawn,good_forced=run(ds,B,r,alg)
    assert not good_forced
    assert H(len(ds))*(max(ds)-max(good_drawn))>=max(ds)-max(requests)

if __name__=="__main__":
    for name in ('2.a','2.b'):
        check((200,25,200,200),25,Q(1,6),
              (192,25,192,192),name,[25,13,15,3,0],raw=True,saving=3)
        check((2700,5,2700,265,2674,2700),245,Q(1,10),
              (2650,5,2650,265,2650,2650),name,[245,145,155,55,74,0,0],raw=True)
    check((1,8,8),2,Q(1,2),(1,7,7),'2.b',[2,2,0,0],exclusive=True)
    check((1,17,17),6,Q(1),(1,14,14),'2.b',[6,6,0,0],exclusive=True)
    print('All six exact comparisons passed.')
