"""Crown reduction, base restoration and exact checks for core.md.
Python 3.10+, assertions enabled, standard library plus the shared rank solver.
"""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'local'))
from rebuild import edge, sides, triples, packable, rank

assert __debug__
def family(line):
    return {edge(*s) for s in line.split()}

def join(*records):
    return tuple(' '.join(x) for x in zip(*records))

def optimal(items,packing=False):
    @lru_cache(None)
    def go(rem):
        if not rem:
            return frozenset()
        s=min(rem,key=lambda t:tuple(sorted(t)))
        if packing:
            return max(go(rem-{s}),{s}|go(frozenset(t for t in rem if s.isdisjoint(t))),key=len)
        return min(({x}|go(frozenset(t for t in rem if x not in t)) for x in sorted(s)),key=len)
    return set(go(frozenset(map(frozenset,items))))

def crown(V,A):
    pairs,paid=set(),set()
    while True:
        N={v:set().union(*(t-{v} for t in A if v in t)) for v in V}
        choice=None
        for j in range(1,len(V)+1):
            for I in combinations(sorted(V),j):
                P=set().union(*(N[v] for v in I))
                if P.isdisjoint(I) and len(P)<=j:
                    choice=(set(I),P)
                    break
            if choice:
                break
        if not choice:
            return pairs,paid,A
        I,P=choice
        matching=optimal([t for t in A if t&I and t&P],True)
        assert len(matching)==len(P)
        pairs|=matching
        paid|=P
        A={t for t in A if not t&(P|I)}
        V=V-(I|P)

def check(tag,data,extra='',steps='',buy=''):
    N,O,M,E=[family(v) for v in (*data,extra)]
    F=set().union(*map(sides,N))|O|M|E
    H={v for t in F for v in t if v.islower()}
    X={edge('x',v) for v in H}
    ends=set().union(*M)
    assert 'x' not in H and not ends&H and len(ends)==2*len(M) and not M&O
    assert packable(N,F-M) and all(len(H.intersection(n))==2 for n in N)
    q=len(N)
    assert [rank(G) for G in (F,F-M,(F-M)|X)]==[q]*3
    T,Tx=triples(F),triples(F|X)
    owner={e:n for n in N for e in sides(n)}
    base={n:edge(*H.intersection(n)) for n in N}
    legs={n:sides(n)-{base[n]} for n in N}
    tip={n:next(iter(set(n)-H)) for n in N}
    bases=set(base.values())
    assert bases=={e for e in F if set(e)<=H}
    contacts={t for t in T if len(H.intersection(t))==1}
    label={t:edge(*(set(t)-H)) for t in contacts}
    cl={t:sides(t)-{label[t]} for t in contacts}
    internal={t for t in contacts if label[t] in O and set(label[t])<=ends}
    active=set().union(*(cl[t] for t in internal))
    assert all(len(legs[n]&active)<=1 for n in N)
    hard={t for t in contacts if label[t] in M and not (cl[t]&active)}
    des={min(t for t in hard if label[t]==l) for l in {label[z] for z in hard}}
    occupied=set().union(*(cl[t] for t in des))
    B={owner[e] for e in occupied if e in owner}
    D=len(B)-len(des)
    L=set().union(*(legs[n]-occupied for n in B))
    displacements,used,removed=set(),set(),set()
    step=family(steps)
    assert step<=T-N
    for tri in sorted(step):
        old, = (sides(tri)&L)
        assert owner[old] in B
        b = edge(*H.intersection(tri))
        inc, = sides(tri)-{old,b}
        assert inc not in active and b not in used and owner[b]!=owner[old]
        used.add(b)
        removed.add(old)
        L.remove(old)
        if inc in owner:
            n=owner[inc]
            assert n not in B|displacements
            displacements.add(n)
            L.update(legs[n]-{inc})
    p,g=len(step),len(step)-len(displacements)
    assert used<={base[n] for n in B|displacements}
    assert len(L)==len({next(iter(set(e)-H)) for e in L})
    contact={frozenset(cl[t]):t for t in internal if cl[t]<=L}
    R=set(contact)
    C={label[t] for t in des}|family(buy)
    C|=set().union(*(legs[n]&active for n in N-B-displacements))
    C|=optimal([sides(t) for t in contacts-set(contact.values()) if not sides(t)&C])
    assert C<=F
    c=len(C)
    R0,CP,CM=set(),set(),set()
    for a in sorted(H):
        V={e for e in L if a in e}
        pairs,paid,remain=crown(V,{t for t in R if t<=V})
        R0|=remain
        CP|=paid
        CM|=pairs
    d=len(CP)
    MM,CC=optimal(R0,True),optimal(R0)
    m0,b0=len(MM),len(CC)
    m=d+m0
    assert len(CM)==d and len(optimal(R,True))==m and len(optimal(R))==b0+d
    comparison=(N-B-displacements)|des|step|{contact[t] for t in CM|MM}
    r=len(comparison)
    assert packable(comparison,F) and r==q-D+g+m
    block=C|CP|CC|bases
    assert len(block)<=q+c+d+b0 and all(sides(t)&block for t in Tx)
    V0=set().union(*R0)
    rows={next(iter(H.intersection(v))) for v in V0}
    k=len(rows)
    assert b0<=2*m0-k
    covered={edge('x',a) for a in rows}
    free={base[owner[v]]:v for v in V0 if base[owner[v]] not in used}
    e=len(V0)-len(free)
    assert e<=p
    A=(bases-free.keys())|C|CP|removed|covered
    marks=set()
    chain=[]
    while True:
        spoken=A|(V0-marks)
        uncovered={t for t in T if len(H.intersection(t))==2 and not sides(t)&spoken}
        assert not uncovered&N
        if not uncovered:
            break
        new={edge(*H.intersection(t)) for t in uncovered}
        assert new<=free.keys() and not (new&A)
        chain.append(''.join(''.join(b) for b in sorted(new)))
        A|=new
        marks.update(free[b] for b in new)
    J=free.keys()-A
    deficit=optimal({t for t in R0 if t<=marks})
    spoken|=deficit
    assert {t for t in Tx if not sides(t)&spoken}<=triples(J)
    assert len(spoken)<=q+c+d+p+k+e+len(deficit)
    head={frozenset(sides(t)):t for t in triples(J)}
    packing,cover=optimal(head,True),optimal(head)
    assert all(not sides(t)&J for t in comparison)
    assert packable(comparison|{head[t] for t in packing},F)
    spoken|=cover
    assert spoken<=F|X and all(sides(t)&spoken for t in Tx)
    s=(2*m0-b0-k)+(p-e)+2*(q-D-p+g-c)+2*(q-r-len(packing))
    assert len(spoken)+len(block)<=4*q+len(cover)-2*len(packing)+len(deficit)-s

    incoming={}
    for v in V0:
        a, = H.intersection(v)
        n=owner[v]
        b, = set(base[n])-{a}
        Ns={next(iter(set(base[owner[w]])-{a})) for t in R0 if v in t for w in t-{v}}
        assert len(Ns)>=2
        for t in T-{n}:
            if base[n] not in sides(t) or len(H.intersection(t))!=2:
                continue
            Z, = set(t)-H
            assert any(edge(b,h,Z) not in N for h in Ns)
            z=edge(a,Z)
            assert z in owner and not ((legs[owner[z]]-{z})&active)
            incoming.setdefault(z,{})[b]=Ns
    shapes=[]
    for n in N:
        u,v=sorted(legs[n])
        if u not in incoming or v not in incoming:
            continue
        P,Q=incoming[u],incoming[v]
        assert P.keys()==Q.keys() and len(P)<=2
        b=next(iter(sorted(P)))
        if len(P)==1:
            shapes.append('common')
            continue
        z=tip[n]
        b,j=sorted(P)
        h,=P[b]-{j}
        l,=P[j]-{b}
        assert h!=l and P=={b:{h,j},j:{b,l}} and Q=={b:{l,j},j:{b,h}}
        assert edge(h,z) not in F and edge(l,z) not in F
        bu,ju=edge(b,z),edge(j,z)
        if owner[bu]==owner[ju]:
            shapes.append('paired')
        else:
            assert not ((legs[owner[bu]]-{bu})&active) and not ((legs[owner[ju]]-{ju})&active)
            shapes.append('separate')
    print(tag, 'ranks', q,q,q, 'crown, residual matching, rows',d,m0,k, 'shape',','.join(sorted(shapes)) or '-')
    print('  restore', '/'.join(chain) or '-', 'deficit, slack',len(deficit),s,
          'base, spoke, comparison, head rank',len(block),len(spoken),r,len(packing))
    return s-len(deficit)

OLD=('asA atB auC avD awE bsF btG buH bvI bwJ','AB BC CD DE EA FG GH HI IJ JF','AF BG CH DI EJ')
BOUNDARY=('abR ahS adP bdT afT fhV cdD chK cbQ cgT ghW brX rsA dtY tuB alA cmB',
          'RS RP TV DK DQ TW XA YB SA KB','RX DY SK PN QO TU VZ WH AC BE')
PATHS=('abR ahS ajL akK cbU chV cjW ckY acT azZ cwD','RS LK RK UW VY UY LZ ZS VD DW','TX')
RINGS=('eb0 eh1 ej2 ek3 ez4 fb5 fh6 fj7 fk8 fw9','01 12 23 34 40 56 67 78 89 95','R0 S1 L2 K3 Z4 U5 V6 W7 Y8 D9')
STARS=(RINGS[0]+' eiA foB','0A 1A 2A 3A 4A 5B 6B 7B 8B 9B',RINGS[2]+' AI BO')
if __name__=='__main__':
    assert check('forced reversals',BOUNDARY)>=0
    assert check('two rounds',join(OLD,('acT syT','','TU')),'cU uA')>=0
    assert check('adjacent',join(OLD,('acT syT tzT','','TU')),'cU')>=0
    step=join(OLD,('akU dsU kyW dhV hyX','UV WX','UW VX'))
    assert check('permanent step',step,steps='asU')>=0
    assert check('paired paths, separate',join(PATHS,RINGS,('biT klT','','')))>=0
    assert check('paired paths, common native',join(PATHS,STARS,('bkT','','')))>=0

    def fan(i):
        n='syT tzT ulT vmT wnT'.split()[:i]+'yhK zhL lhM mhN nhO'.split()[:i]
        return join(OLD,('acT '+' '.join(n),' '.join('T'+v for v in 'KLMNO'[:i]),
                         'TU '+' '.join(a+b for a,b in zip('KLMNO'[:i],'PQRVW'))))
    assert check('saturate packing slack',fan(4),'cU')==0
    assert check('need one more unit',fan(5),'cU')==-1
    assert check('reroute one step',fan(5),'cU',steps='asT')>=0
