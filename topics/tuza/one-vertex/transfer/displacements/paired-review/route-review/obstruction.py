"""Direct audit of the rank-17 conflict including all retirements and orders."""
from itertools import permutations
from orient import *

g=Graph(B)
assert g.q==17 and g.exposed==g.base.keys()
assert len(g.oc)==len(g.internal)==len(g.labels)==10
assert all(k==1 for k in g.labels.values())
assert g.collisions=={word('aRP'):word('aT'),word('cDQ'):word('cT')}
assert g.w=={('a','b','T'):{('h','RS')},('c','d','T'):{('h','DK')}}
assert g.by_leg['Ta']=='af' and g.by_leg['Tc']=='cg'
assert g.adj['af']==words('fTV') and g.adj['cg']==words('gTW')
assert g.touch[word('fTV')]=={'af','fh'} and g.touch[word('gTW')]=={'cg','gh'}
assert g.by_leg['Tb']==g.by_leg['Td']=='bd' and not g.adj['bd']
hard=g.contacts-g.oc
assert hard==words('bRX dDY hSK')
active={g.base[u]+a for u,a in g.head.items()}
assert all(not active&g.ts[t] and 'T' not in t for t in hard)
blocked=set().union(*(g.touch[t] for t in hard))
assert blocked==words('ab br cd dt ah ch')
assert blocked<=g.head.keys()
leaves=orders=0
for L,allowed in choices(g):
    leaves+=1
    assert not allowed
    forbidden=clauses(g,L)
    assert forbidden=={frozenset([('abT',False)]),frozenset([('cdT',False)]),
                       frozenset([('abT',True),('cdT',True)])}
    soft=optional(g,L)
    assert soft|L>={'ad','bc'}
    for order in permutations(sorted(hard)):
        bl=set()
        shield={}
        assigned=set().union(*(g.start[u] for u in L&g.start.keys()))
        assert all(len(g.start[u])==1 for u in L&g.start.keys())
        for step in order:
            # Every hard contact has active opposite legs and all possible
            # directed requests lie at the distinct exterior tip T.
            bl.update(g.touch[step])
            for t in sorted(g.internal):
                if g.touch[t]&(bl-L-soft):
                    assigned.add(t)
            for u in sorted(bl&(L|soft)):
                c=g.parent[u]
                incident=only(g.adj[u])
                if c not in shield:
                    assigned.add(incident)
                    shield[c]=u
            supported=set().union(*(g.touch[t] for t in assigned))-L-soft
            assert bl<=supported|set(shield.values())
        assert bl==blocked
        assert not soft&bl
        assert not {'ab','ah','cd','ch'}&shield.keys()
        retained={t for t in g.internal if g.touch[t]<=bl and g.touch[t]&(L|soft)<=set(shield.values())}
        assert retained==words('aRS cDK') and retained<=assigned
        live={t[2] for t in retained}
        assert all(not g.touch[t]&shield.keys() and t not in g.collisions for t in retained)
        assert all(len(g.adj[u]&assigned)==2 for t in retained for u in g.touch[t])
        assert all(g.head[c] not in live for c in shield)
        assert all(len(g.adj[g.parent[u]]&assigned)==2 for u in soft)
        # No eligible blocked target, external mark, sponsorship, unresolved
        # pair, reservation in a live row, or special switch.
        drops={u for u in supported&bl if g.head[u] in live}
        assert drops=={'ab','ah','cd','ch'} and not triangles(drops)
        issued={a+b+z for (a,b,z),W in g.w.items() if side(a,b) in drops
                and any(label+a in assigned for h,label in W)}
        assert issued=={'abT','cdT'}
        orders+=1

assert leaves==1296 and orders==7776
print("ranks",g.q,g.q,g.q,"sets",leaves,"orders",orders,"orientations",0)

comparison=hard|retained|{g.native[u] for u in g.base.keys()-blocked}
assert comparison<=g.ts.keys() and len(comparison)==16
assert len(set().union(*(g.ts[t] for t in comparison)))==48
core={t[:2] for t in hard}|{e for e in active if g.by_leg[e] not in blocked}
base=g.base.keys()|core|words('aR cD')
spoke=(g.base.keys()-drops)|core|{side('x',a) for a in live}|{g.base[u]+g.head[u] for u in drops}
def misses(C):
    assert C<=g.f|g.x
    return {t for t,e in g.tx.items() if not e&C}
assert len(base)==len(spoke)==32 and not misses(base)
assert misses(spoke)==words('abT cdT') and g.ts[word('abT')].isdisjoint(g.ts[word('cdT')])
assert not any(not misses(spoke|{e}) for e in (g.f|g.x)-spoke)
repairs=[a for a in combinations((g.f|g.x)-spoke,2) if not misses(spoke|set(a))]
assert len(repairs)==9
assert not misses(spoke|words('bT dT'))
print("comparison",len(comparison),"base",len(base),"before",len(spoke),
      "missed",len(misses(spoke)),"two-edge repairs",len(repairs))

# The distinct-outside-head comparison uses only four ordinary labels.
remove=words('abR ahS adP bdT afT fhV cdD ckK cbQ cgT gkW')
insert=words('ahS ckK aRP cDQ fTV gTW adT cbT xab xcd xfh xgk')
available=set().union(*(pairs(t) for t in remove))|words('RP DQ TV TW')|{side('x',a) for a in 'abcdfghk'}
assert len(set().union(*(pairs(t) for t in remove)))==3*len(remove)==33
assert insert<=triangles(available).keys()
assert len(set().union(*(pairs(t) for t in insert)))==3*len(insert)==36
# On identifying k and h the only repeated edge is xh.
multiplicity=Counter(e for t in insert for e in pairs(t.replace('k','h')))
assert {e:n for e,n in multiplicity.items() if n>1}=={'hx':2}
print("disjoint partners",len(remove),len(insert),"shared partner repeats hx")
