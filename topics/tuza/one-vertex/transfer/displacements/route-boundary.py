"""A genuine obstruction to simultaneous one-legged payments, 29 December 2026.
Run with Python 3.10+, assertions enabled. No third-party packages.
"""
from itertools import combinations, product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'local'))
from rebuild import edge, sides, triples, packable, rank

assert __debug__
def family(line):
    return {edge(*s) for s in line.split()}

N = family('abR ahS adP bdT afT fhV cdD chK cbQ cgT ghW brX rsA dtY tuB alA cmB')
O = family('RS RP TV DK DQ TW XA YB SA KB')
M = family('RX DY SK PN QO TU VZ WH AC BE')
F = set().union(*map(sides,N))|O|M
H = {h for e in F for h in e if h.islower()}
X = {edge(h,'x') for h in H}
E = set().union(*M)
assert len(E)==2*len(M) and all(not s.islower() for s in E)
assert all(len(set(n)&H)==2 and set(n)-H<=E for n in N)
assert packable(N,F-M)
ranks=[rank(G) for G in (F,F-M,(F-M)|X)]
assert ranks==[len(N)]*3
print('ranks',*ranks)

T = triples(F)
bases={n:edge(*(set(n)&H)) for n in N}
assert set(bases.values())=={e for e in F if set(e)<=H}
tip={n:next(iter(set(n)-H)) for n in N}
legs={n:sides(n)-{bases[n]} for n in N}
owner={e:n for n in N for e in sides(n)}
contacts={t for t in T if len(set(t)&H)==1}
label={t:edge(*(set(t)-H)) for t in contacts}
cl={t:sides(t)-{label[t]} for t in contacts}
touch={t:{owner[e] for e in cl[t]} for t in contacts}
ordinary={t for t in contacts if label[t] in O}
assert len(ordinary)==len(O)==len({label[t] for t in ordinary})
active=set().union(*(cl[t] for t in ordinary))
inc={n:{t for t in ordinary if n in touch[t]} for n in N}
assert all(len(legs[n]&active)<=1 for n in N)
hard=contacts-ordinary
assert hard==family('bRX dDY hSK')
assert all(not (cl[t]&active) for t in hard)
blocked=set().union(*(touch[t] for t in hard))
assert len(blocked)==6 and all(inc[n] for n in blocked)
listed=set().union(*(legs[n]&active for n in blocked))
rows={t for t in ordinary if cl[t]<=listed}
assert rows==family('aRS cDK')

requests={}
dirty={}
for n in N:
    for t in inc[n]:
        a, = H.intersection(t)
        b, = set(bases[n])-{a}
        p, = touch[t]-{n}
        f, = set(bases[p])-{a}
        for v in T-{n}:
            if bases[n] not in sides(v) or len(set(v)&H)!=2:
                continue
            Z, = set(v)-H
            if edge(b,f,Z) in N:
                dirty[t] = edge(a,Z)
            else:
                requests.setdefault(a+b+Z,set()).add((n,t))
assert requests=={'abT':{(edge(*'abR'),edge(*'aRS'))},
                  'cdT':{(edge(*'cdD'),edge(*'cDK'))}}
assert set(dirty)==family('aRP cDQ')
assert all(len(inc[n])>=2 for t in rows for n in touch[t])
assert all(len(inc[t])==1 for t in family('adP cbQ'))
print('ordinary labels, hard designations, blocked, row edges',len(O),len(hard),len(blocked),len(rows))
print('clean requests',*sorted(requests))

def admissible(source):
    a,b,z = source
    L = set()
    for e in (edge(a,z),edge(b,z)):
        n=owner[e]
        if not (legs[n]-{e})&active:
            L.add(e)
    return L
A,B=map(admissible,('abT','cdT'))
assert A==family('bT') and B==family('dT')
assert owner[edge(*'bT')]==owner[edge(*'dT')]==edge(*'bdT')
assert all(owner[e]==owner[f] and e!=f for e,f in product(A,B))
print('each admits one direction, both require opposite legs of bdT')

leaves=sorted(n for n in N if len(inc[n])==1)
approved=0
for k in range(len(leaves)+1):
    for C in combinations(leaves,k):
        L=set(C)
        if any(touch[t]<=L for t in ordinary):
            continue
        if any(not any(p in touch[u] for u in ordinary-{t}) for t in dirty
               for n in L&touch[t] for p in touch[t]-{n}):
            continue
        approved+=1
        assert not L.intersection(set().union(*(touch[t] for t in rows)))
        for pairs in requests.values():
            assert all(n not in L and touch[t]<=blocked for n,t in pairs)
print('all valid prescribed leaf sets fail',approved)

# An ordinary run trying to drop both active rows.
dropped=set().union(*(touch[t] for t in rows))
pay=set().union(*(legs[n]&active for n in N-blocked))
designated={label[t] for t in hard}
core=designated|pay
spoke=core|{bases[n] for n in N-dropped}|family('xa xc')|set().union(*(cl[t] for t in rows))
base=core|set(bases.values())|family('aR cD')
compare=(N-blocked)|hard|rows
assert packable(compare,F)
assert len(compare)==16 and not triples({bases[n] for n in dropped})
Tx=triples(F|X)
def bad(C):
    return {t for t in Tx if not (sides(t)&C)}
assert not bad(base)
assert bad(spoke)==family('abT cdT')
assert bad(spoke|A)==family('cdT') and bad(spoke|B)==family('abT')
assert not bad(spoke|A|B)
print('comparison, base, spoke before repair, after repair',len(compare),len(base),len(spoke),len(spoke|A|B))


old=family('abR ahS adP bdT afT fhV cdD ckK cbQ cgT gkW')
new=family('ahS ckK aRP cDQ fTV gTW adT cbT xab xcd xfh xgk')
Z=set().union(*map(sides,old))|O|{edge('x',h) for h in 'abcdfghk'}
assert packable(old,Z) and packable(new,Z) and len(new)==len(old)+1
