"""Compare direct tests with unary/binary forbidden choices on the same data."""
from itertools import combinations, product
from collections import defaultdict, Counter
from examples import *

assert __debug__

def subsets(items,limit=None):
    items=sorted(items)
    for k in range(len(items)+1 if limit is None else 1+min(limit,len(items))):
        for sel in combinations(items,k):
            yield frozenset(sel)

def valid(g,L):
    return (L<=g.singleton and not L&{g.parent[u] for u in L}
            and all(g.start[u] for u in g.start.keys()&L))

def variables(g,L):
    assert valid(g,L)
    return {''.join(t) for t in g.w if word(t[:2]) not in L}

def optional(g,L):
    return {u for u in g.start.keys()-L if len(g.adj[g.parent[u]])>1}

def test(g,L,reversed_set):
    """Direct criterion. Group directed requests by actual receiver."""
    W=variables(g,L)
    assert reversed_set<=W
    at=defaultdict(lambda:defaultdict(set))
    reversed_owners=set()
    for t in W:
        a,b,z=t
        if t in reversed_set:
            if z+b not in g.by_leg:
                return False
            u=g.by_leg[z+b]
            if g.adj[u] or (z not in g.ends and g.ordinary[u]):
                return False
            if any(a in s and z in s for s in g.internal):
                return False
            if (b,z) in g.owner:
                h=g.owner[b,z]
                partner=word(a+h)
                if partner in g.base and g.adj[word(a+b)]&g.adj[partner]:
                    if partner not in L|optional(g,L):
                        return False
            reversed_owners.add(u)
            at[u][b].add(t)
            continue
        v=g.by_leg[z+a]
        at[v][a].add(t)
        for contact in g.ordinary[v]:
            if contact[2]==a or (z in g.ends and contact not in g.internal):
                continue
            partner=only(g.touch[contact]-{v})
            d=only(set(partner)-{contact[2]})
            if d==b or all(h==d for h,_ in g.w[tuple(t)]):
                return False
    for u,group in at.items():
        if len(group)<2:
            continue
        if u in reversed_owners:
            return False
        for p,q in product(*group.values()):
            both=[(h,k) for (h,r),(k,s) in product(g.w[tuple(p)],g.w[tuple(q)]) if r!=s]
            if not both:
                continue
            if p[1]==q[1]:
                if g.adj[u] or (u not in g.exposed and g.ordinary[u]):
                    return False
            elif not any(len({h,k,p[1],q[1]})==4 for h,k in both):
                return False
            else:
                raise AssertionError("Impossible rank with spokes")
    return True

def clauses(g,L):
    """Generate all minimal obstructions of size 1 or 2. A literal is
    (variable, reversal) and a forbidden conjunction means its negated clause.
    This routine never calls the direct criterion."""
    V=variables(g,L)
    active={g.base[u]+a for u,a in g.head.items()}
    leaves=L|optional(g,L)
    invalid=set()
    good={}
    for p in V:
        a,b,z=p
        w=g.w[tuple(p)]
        direct=g.by_leg[z+a]
        c=only(set(direct)-{a})
        blocked=False
        for s in g.ordinary[direct]:
            if s[2]==c and (direct not in g.exposed or s in g.internal):
                v=only(set(s[:2])-{z})
                d=g.owner[c,v]
                if b==d or {i for i,r in w}=={d}:
                    blocked=True
        if blocked:
            invalid.add(frozenset([(p,False)]))
        else:
            good[p,False]=(direct,a)
        u=g.by_leg.get(z+b)
        bad=(u is None or bool(g.adj[u] if u in g.exposed else g.ordinary[u])) if u else True
        bad |= z+a in active
        source=word(a+b)
        for t in g.adj[source]:
            if g.collisions.get(t)==z+a and not (g.touch[t]-{source})<=leaves:
                bad=True
        if bad:
            invalid.add(frozenset([(p,True)]))
        else:
            good[p,True]=(u,b)
    for left,right in combinations(good,2):
        p,r=left
        q,s=right
        u,a=good[left]
        v,c=good[right]
        if p==q or u!=v or a==c:
            continue
        cut=r or s
        if not cut:
            pairs={frozenset([i,j,p[1],q[1]]) for i,k in g.w[tuple(p)] for j,l in g.w[tuple(q)] if k!=l}
            if pairs:
                cut=(all(len(z)<4 for z in pairs) if p[1]!=q[1]
                     else bool(g.adj[u] if u in g.exposed else g.ordinary[u]))
        if cut:
            invalid.add(frozenset([left,right]))
    return invalid

def solutions(g,L):
    V=variables(g,L)
    forbidden=clauses(g,L)
    for flip in subsets(V):
        orient={(p,p in flip) for p in V}
        allowed=not any(s<=orient for s in forbidden)
        assert test(g,L,flip)==allowed
        if allowed:
            yield flip

def choices(g,limit=None):
    for L in subsets(g.singleton,limit):
        if valid(g,L):
            yield L,list(solutions(g,L))

if __name__=='__main__':
    for name,(data,prescribed,flips) in (inputs|mix|{'boundary':(B,'','')}).items():
        g=Graph(data)
        L={word(t[:2]) for t in prescribed.split()}
        assert valid(g,L)
        checked=approved=num=count=0
        for leaves,directions in choices(g):
            count+=1
            num+=bool(directions)
            checked+=1<<len(variables(g,leaves))
            approved+=len(directions)
        if name!='boundary':
            assert set(flips.split()) in list(solutions(g,L))
        else:
            assert count==1296 and num==0
        print(f"{name:21}",g.q,len(g.w),count,num,checked,approved)
