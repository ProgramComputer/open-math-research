"""Exact girth-five profile with two thick legs in one owner. Python 3.10+."""
from itertools import combinations,product
from functools import cache

def edges(t):
    return set(combinations(sorted(t),2))
def triangles(g):
    v=sorted({x for e in g for x in e})
    return [''.join(t) for t in combinations(v,3) if edges(t)<=g]
def rank(g):
    t=triangles(g)
    conflict=[sum(1<<j for j,v in enumerate(t) if edges(u)&edges(v)) for u in t]
    @cache
    def size(m):
        if not m:return 0
        i=(m&-m).bit_length()-1
        return max(1+size(m&~conflict[i]),size(m^(1<<i)))
    return size((1<<len(t))-1)

p0='acT abP afQ bdQ ceV deT ahS cjW akY clZ'.split()
o='PS VW PY VZ'.split()
for pattern in ('','a','c','ac'):
    p=p0+(['aiU','cmU'] if pattern=='ac' else [])
    heads=sorted({v for t in p for v in t if v.islower()})
    packed=set().union(*(edges(t) for t in p))
    assert len(packed)==3*len(p)
    base=packed|set().union(*(edges(t) for t in o+['fT']))
    star={tuple(sorted(('x',h))) for h in heads}
    ext=[] if not pattern else ['TU']+[h+'U' for h in pattern]
    F=base|set().union(*(edges(t) for t in ext))
    roles={(h,t):{l for l in o if t in l and edges(h+l)<=base}
           for a,b,t in p for h in (a,b)}
    while True:
        old=sum(map(len,roles.values()))
        for a,b,t in p:
            for u in 'PQSTVWYZU':
                if edges(a+b+u)<=F:
                    for h in (a,b):
                        if roles[h,t]:
                            assert (h,u) in roles
                            roles[h,u]|=roles[h,t]
        if old==sum(map(len,roles.values())):break
    assert roles['a','T']=={'PS','PY'}
    assert roles['c','T']=={'VW','VZ'}
    assert {t for t in p if all(len(roles[h,t[2]])>1 for h in t[:2])}=={'acT'}
    # Loose cover check for all switch sets, paying every ordinary label separately.
    # The branch argument gives the numerical budget. Here we check the boundary.
    for binary in product((0,1),repeat=2):
        Y={h for h,b in zip('ac',binary) if b}
        cover={tuple(sorted(('x',h))) for h in Y}|set().union(*(edges(t) for t in o))
        for a,b,t in p:
            selected=[h for h in (a,b) if h in Y and len(roles[h,t])>1]
            if selected:cover.update(tuple(sorted((h,t))) for h in selected)
            else:cover.add(tuple(sorted((a,b))))
        if pattern and len(Y)<2:cover.add(('T','U'))
        assert all(edges(t)&cover for t in triangles(F|star))
        assert len(cover)<=2*len(p)
    M = {('T','U')} if pattern else set()
    ranks = rank(F), rank(F-M), rank((F-M)|star), rank(F|star)
    assert ranks == (len(p),)*3 + (len(p)+int(bool(pattern)),), ranks
    print(pattern or "none", "F F-M K G", *ranks, "all four switch sets passed")
