"""Small exact tests for the proposed packing lemmas, Python 3.10+."""
import itertools as it
from functools import cache
from collections import Counter

def test_units():
    V=range(6)
    edges={e:1<<i for i,e in enumerate(it.combinations(V,2))}
    def mask(v):
        return sum(edges[e] for e in it.combinations(v,2))
    tri=[mask(t) for t in it.combinations(V,3)]
    cliques=[(mask(c),len(c)-3) for n in (4,5) for c in it.combinations(V,n)]
    @cache
    def pack(g):
        ts=[t for t in tri if t&g==t]
        if not ts:
            return ((),)
        sol={tuple(sorted((t,)+p)) for t in ts for p in pack(g^t)}
        best=max(map(len,sol))
        return tuple(p for p in sol if len(p)==best)
    @cache
    def cover(g):
        for t in tri:
            if t&g==t:
                return 1+min(cover(g^e) for e in edges.values() if e&t)
        return 0
    total=Counter()
    for g in range(1<<len(edges)):
        ts=[t for t in tri if t&g==t]
        cs=[(q,w) for q,w in cliques if q&g==q]
        for p in pack(g):
            a=sum(p)
            units=[]
            used=[]
            for q,w in cs:
                members=[t for t in p if t&q==t]
                if len(members)==w and q&a==sum(members):
                    units.append(q)
                    used.extend(members)
            assert len(set(used))==len(used)
            d=a^sum(used)
            assert all(t&d or any(t&q==t for q in units) for t in ts)
            r=len(p)-len(used)
            total['packings']+=1
            if r<=1:
                assert cover(g)<=2*len(p)
                total['r<=1']+=1
            if units:
                total['with units']+=1
            if any(x&y for x,y in it.combinations(units,2)):
                total['overlapping units']+=1
            for t in p:
                if t in used: continue
                # An exceptional owner cannot survive any classified restriction
                # obtained just by deleting other packed owners.
                for m in range(1<<len(p)):
                    dropped=sum(u for i,u in enumerate(p) if m>>i&1)
                    if dropped&t: continue
                    h=g^dropped
                    touching=t
                    while True:
                        grow=touching
                        for x in ts:
                            if x&h==x and x&touching: grow|=x
                        if grow==touching: break
                        touching=grow
                    assert all(touching!=q for q,_ in cs)
                    total['exceptional owner residuals']+=1
    print(dict(total))

def test_fano():
    # The Fano plane is an abstract first failure, not a graph realization.
    lines={frozenset((x,y,x^y)) for x,y in it.combinations(range(1,8),2)}
    count=0
    for a,c in it.product(lines,repeat=2):
        slots=list(a)
        options=[(e,t) for e in slots for t in lines if e in t]
        domains=[{e} if e in c else t&c for e,t in options]
        for selected in it.product(*domains):
            labels=dict(zip(options,selected))
            # With one owner the spanning tree must reach all three colors.
            assert any(set(vals)==c for vals in it.product(*[
                {labels[e,t] for t in lines if e in t} for e in slots]))
            count+=1
    print('Fano labeling tests',count)
    # The second assertion in tree.md uses geometry and fails on the Fano plane.
    assert all(t&u for t,u in it.combinations(lines,2))

def test_joint_witnesses():
    # A K5 may be packed avoiding any two incident edges.
    facts=0
    for n in [4,5]:
        V=range(n)
        E=list(it.combinations(V,2))
        triangles=[set(it.combinations(t,2)) for t in it.combinations(V,3)]
        for e,f in it.combinations(E,2):
            if not set(e)&set(f):
                continue
            assert any(len(set().union(*selected))==3*(n-3)
                       and not set().union(*selected)&{e,f}
                       for selected in it.combinations(triangles,n-3))
            facts+=1
    print('Clique avoidance tests',facts)
    # Two candidate K5 units with common owner 123.
    g=set(it.combinations('12345',2)) | set(it.combinations('12367',2))
    four=[set(it.combinations(t,2)) for t in ['124','345','136','267']]
    assert set().union(*four)<=g and len(set().union(*four))==12

if __name__=='__main__':
    test_units()
    test_fano()
    test_joint_witnesses()
