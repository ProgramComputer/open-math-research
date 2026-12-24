"""Exact tests of graph and abstract cycle steps, using only the standard library."""
from functools import lru_cache
from itertools import combinations
from collections import Counter

@lru_cache(None)
def nu(ts):
    if not ts:
        return 0
    t = ts[0]
    return max(nu(ts[1:]),1+nu(tuple(s for s in ts if not s&t)))

@lru_cache(None)
def tau(ts):
    if not ts:
        return 0
    return 1+min(tau(tuple(s for s in ts if not s&e)) for e in bits(ts[0]))

def bits(m):
    while m:
        b = m & -m
        yield b
        m -= b

@lru_cache(None)
def supports(ts):
    if not ts:
        return (0,)
    t=ts[0]
    skip=ts[1:]
    rest=tuple(s for s in ts if not s&t)
    return tuple(set((supports(skip) if nu(skip)==nu(ts) else ())+
                     (tuple(t|u for u in supports(rest)) if 1+nu(rest)==nu(ts) else ())))

def graphs():
    n=6
    edges=list(combinations(range(n),2))
    masks={e:1<<i for i,e in enumerate(edges)}
    def induced(s):
        return sum(masks[e] for e in combinations(sorted(s),2))
    stars=[sum(masks[e] for e in edges if v in e) for v in range(n)]
    triples=[induced(t) for t in combinations(range(n),3)]
    stats=Counter()
    for m in range(1<<len(edges)):
        ts=tuple(t for t in triples if t&m==t)
        stats['graphs']+=1
        for star in stars:
            h=tuple(t for t in ts if not t&star)
            link=sum(t&~star for t in ts if t&star)
            k4=any(t&link==t for t in h)
            for p in supports(h):
                b=(p&link).bit_count()
                assert tau(ts)-2*nu(ts)<=tau(h)-2*nu(h)+b
                if not k4:
                    assert b<=nu(h)
                stats['apex_packing_supports']+=1
            if not k4 and nu(h)==tau(h):
                assert tau(ts)<=2*nu(ts)
                stats['apex_konig']+=1
    print(dict(stats))

def cycle(k):
    # Test all possible external-neighbor sets after necessary shortest-hole
    # and K4-free conditions. No triple of consecutive neighbors is allowed.
    r=k//2
    stats=Counter()
    for m in range(1,1<<k):
        s=[i for i in range(k) if m>>i&1]
        gaps=[(b-a)%k or k for a,b in zip(s,s[1:]+s[:1])]
        if any(g==h==1 for g,h in zip(gaps,gaps[1:]+gaps[:1])):continue
        if any(3<=g<k-2 and g%2 for g in gaps):continue
        stats['patterns']+=1
        if sum(g//2 for g in gaps)<r:
            assert gaps.count(1)>=3
            stats['nonaugmenting']+=1
        if 1 not in gaps:
            assert len(s)==1 or len(s)==2 and min(gaps)==2
        if gaps.count(1)==1:
            assert all(g==1 or g%2==0 for g in gaps)
    print(k,dict(stats))

def ladder():
    # A shortest square of a long cycle: include consecutive and distance-two edges.
    # The extra triangles use private edges of C, in a distance-two pair and a singleton.
    k=13
    edges={tuple(sorted((i,(i+d)%k))) for d in (1,2) for i in range(k)}
    edges.update([(0,4),(1,13),(3,13)])
    triangles=[set(combinations(t,2)) for t in combinations(range(k+1),3)
               if set(combinations(t,2))<=edges]
    assert len(triangles)==k+2
    assert not any(set(combinations(t,2))<=edges for t in combinations(range(k+1),4))
    shared={tuple(sorted((i,(i+1)%k))) for i in range(k)}
    residual=[t for t in triangles if not t&shared]
    assert len(residual)==2 and not residual[0]&residual[1]
    ids={e:1<<i for i,e in enumerate(sorted(edges))}
    ts=tuple(sum(ids[e] for e in t) for t in triangles)
    assert nu(ts)==k//2+1
    print('nested pair and singleton',len(ts),nu(ts),tau(ts))

if __name__=='__main__':
    graphs()
    for k in range(5,16,2):
        cycle(k)
    ladder()
