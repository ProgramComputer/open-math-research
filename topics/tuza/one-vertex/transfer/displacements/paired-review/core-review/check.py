"""Independent graph tests of core.md. No supplied constructor is imported."""
from itertools import combinations,product
from pathlib import Path
from functools import cache
from collections import Counter,defaultdict
import sys
here=Path(__file__).resolve().parent
sys.path[:0]=[str(here.parent),str(here.parent/'joint-review')]
from audit import add,ring,pairs,triangles,rank,side
from enumerate_orders import transversal,packing,only,word
assert __debug__

def words(s):return {word(v) for v in s.split()}
def fan(k):
    natives=['acT']+'syT tzT ulT vmT wnT'.split()[:k]+'yhK zhL lhM mhN nhO'.split()[:k]
    return add(ring,(' '.join(natives),' '.join('T'+u for u in 'KLMNO'[:k]),
                     'TU '+' '.join(('KP LQ MR NV OW').split()[:k]),'cU'))

B=('abR ahS adP bdT afT fhV cdD chK cbQ cgT ghW brX rsA dtY tuB alA cmB','RS RP TV DK DQ TW XA YB SA KB','RX DY SK PN QO TU VZ WH AC BE','')
P=('abR ahS ajL akK cbU chV cjW ckY acT azZ cwD','RS LK RK UW VY UY LZ ZS VD DW','TX','')
Q=('eb0 eh1 ej2 ek3 ez4 fb5 fh6 fj7 fk8 fw9','01 12 23 34 40 56 67 78 89 95','R0 S1 L2 K3 Z4 U5 V6 W7 Y8 D9','')
S=(Q[0]+' eiA foB','0A 1A 2A 3A 4A 5B 6B 7B 8B 9B',Q[2]+' AI BO','')
author={
'forced':(B,''),
'chain':(add(ring,('acT syT','','TU','cU uA')),''),
'adjacent':(add(ring,('acT syT tzT','','TU','cU')),''),
'step':(add(ring,('akU dsU kyW dhV hyX','UV WX','UW VX','')),'asU'),
'paths separate':(add(P,Q,('biT klT','','','')),''),
'paths paired':(add(P,S,('bkT','','','')),''),
'four':(fan(4),''),
'five':(fan(5),''),
'repair':(fan(5),'asT')}
head=('abA asB acC atD auE ebF esG ecH etI euJ ejU bcK bfL bgM bhN biO dcP dfQ dgR dhS diT',
      'AB BC CD DE EA FU GU HU IU JU KL LM MN NO OK PQ QR RS ST TP','AF BG CH DI EJ KP LQ MR NS OT UZ','')
common=('abA ahB ajC akD azE ebF ehG ejH ekI ezJ cbK cuL cvM cwN cyO gbP guQ gvR gwS gyU acT bfT',
        'AB BC CD DE EA FG GH HI IJ JF KL LM MN NO OK PQ QR RS SU UP','AF BG CH DI EJ KP LQ MR NS OU TX','')
extra={
'common':(common,''),
'head triangle':(head,''),
'external':(('abA ahB bhC','AB AC','AD BE','bD'),''),
'free':(('abA acT bfP','','AP TU','cU bT'),'abT'),
'cycle':(('acT dfU dgT agU','','TA UB','cA fB'),'agT dgU'),
'overpay':(fan(4),'','AB CD'),
}

def independent_sets(V,E):
    for k in range(1,len(V)+1):
        for sel in combinations(sorted(V),k):
            I=set(sel)
            if not any(t<=I for t in E):
                yield I

def canonical(t):return tuple(sorted(t))
def matching(A):
    return {frozenset(e) for e in packing({canonical(e):e for e in A})}

@cache
def crowns(vertices,edges):
    """All possible residual graphs and paid sets, up to order of deletion."""
    out=set()
    old_m=len(matching(edges))
    old_b=len(transversal(edges))
    deficient=False
    for I in independent_sets(vertices,edges):
        candidates={e for e in edges if e&I}
        P=set().union(*candidates)-I
        if len(P)>len(I):continue
        deficient=True
        if len(matching(candidates))<len(P):continue
        keep=vertices-I-P
        R=frozenset(e for e in edges if e<=keep)
        assert old_m==len(P)+len(matching(R)) and old_b==len(P)+len(transversal(R))
        for core,paid in crowns(keep,R):
            out.add((core,paid|P))
    if not out:
        assert not deficient
        assert all(sum(v in e for e in edges)>=2 for v in vertices)
        return {(vertices,frozenset())}
    return out

def audit(name,data,step,prepaid='',verbose=True):
    ns,os,ms,es=map(words,data)
    q=len(ns)
    f=set().union(*(pairs(t) for t in ns))|os|ms|es
    H={c for c in ''.join(f) if c.islower()}
    ext=set(''.join(ms))
    assert not 'x' in H and len(ext)==2*len(ms) and not H&ext
    assert not os&ms and all(set(l).isdisjoint(H) for l in os)
    X={side('x',a) for a in H}
    ts=triangles(f)
    tx=triangles(f|X)
    assert all(len(H&set(t))==2 for t in ns) and ns<=ts.keys()
    assert len(set().union(*(ts[t] for t in ns)))==3*q
    assert [rank(triangles(g)) for g in (f,f-ms,(f-ms)|X)]==[q]*3
    base={t[1:]:t[0] for t in ns}
    assert base.keys()=={e for e in f if set(e)<=H}
    assert all(H&set(t) for t in ts)
    native={u:base[u]+u for u in base}
    leg={u:ts[t]-{u} for u,t in native.items()}
    owner={e:u for u,A in leg.items() for e in A}
    contact={t for t in ts if len(set(t)&H)==1}
    cl={t:ts[t]-{t[:2]} for t in contact}
    ordinary={t for t in contact if t[:2] in os}
    internal={t for t in ordinary if set(t[:2])<=ext}
    assert all(cl[t]<=owner.keys() for t in ordinary)
    active=set().union(*(cl[t] for t in internal))
    assert all(len(A&active)<=1 for A in leg.values())
    if name=='external':
        assert leg['ab']<=set().union(*(cl[t] for t in ordinary)) and leg['ab']&active=={'Aa'}
    hard={t for t in contact-ordinary if not cl[t]&active}
    assert len(hard)==len({t[:2] for t in hard})
    des=hard
    blocked_legs=set().union(*(cl[t] for t in des))
    B={owner[e] for e in blocked_legs&owner.keys()}
    D=len(B)-len(des)
    assert len(B)==len({base[u] for u in B})
    initial={only(leg[u]-blocked_legs) for u in B}
    steps=words(step)
    assert steps<=ts.keys()-ns and all(len(set(t)&H)==2 for t in steps)
    assert len(steps)==len({t[0] for t in steps})
    used={t[1:] for t in steps}
    assert len(used)==len(steps)
    removed=set()
    displaced=set()
    L=initial.copy()
    for t in steps:
        old=only(ts[t]&initial)
        inc=only(ts[t]-{t[1:],old})
        assert owner[old]!=t[1:] and inc not in active
        removed.add(old)
        L.remove(old)
        if inc in owner:
            u=owner[inc]
            assert u not in B|displaced
            displaced.add(u)
            L|=leg[u]-{inc}
    assert used<=B|displaced and len(L)==len({e[0] for e in L})
    p=len(steps)
    g=p-len(displaced)
    R={cl[t]:t for t in internal if cl[t]<=L}
    for e in R: assert all(v in active for v in e)
    C=words(prepaid)|{t[:2] for t in des}|{e for e in active if owner[e] not in B|displaced}
    C|=transversal([ts[t] for t in contact-set(R.values()) if not ts[t]&C])
    assert C<=f and all(ts[t]&C for t in contact-set(R.values()))
    c=len(C)
    groups=[]
    select=set()
    expected_m=expected_b=0
    for a in sorted({v[1] for v in L}):
        vertices=frozenset(v for v in L if v[1]==a)
        row=frozenset(e for e in R if e<=vertices)
        assert all(not all(frozenset(t) in row for t in combinations(S,2)) for S in combinations(vertices,3))
        mm=matching(row)
        expected_m+=len(mm)
        expected_b+=len(transversal(row))
        select|=mm
        groups.append(crowns(vertices,row))
    comp={native[u] for u in base.keys()-B-displaced}|des|steps|{R[e] for e in select}
    r=len(comp)
    assert comp<=ts.keys() and r==q-D+g+expected_m
    assert len(set().union(*(ts[t] for t in comp)))==3*r
    results=set()
    count=0
    for parts in product(*groups):
        count+=1
        V=set().union(*(v for v,pay in parts))
        pay=set().union(*(pay for v,pay in parts))
        d=len(pay)
        R0={e for e in R if e<=V}
        assert all(pay&e for e in R if e not in R0)
        rows={v[1] for v in V}
        k=len(rows)
        ordinary_cover=set()
        m0=0
        for a in rows:
            row={e for e in R0 if next(iter(e))[1]==a}
            cv=transversal(row)
            m=len(matching(row))
            assert len(cv)<=2*m-1
            ordinary_cover|=cv
            m0+=m
        b0=len(ordinary_cover)
        assert m0+d==expected_m and b0+d==expected_b
        bcover=base.keys()|C|pay|ordinary_cover
        assert bcover<=f and all(e&bcover for e in tx.values())
        assert len(bcover)<=q+c+d+b0
        dropped={owner[v]:v for v in V if owner[v] not in used}
        e=len(V)-len(dropped)
        assert e<=p
        fixed=(base.keys()-dropped.keys())|C|pay|removed|{side('x',a) for a in rows}
        @cache
        def restore(marks):
            purchase=fixed|marks|(V-{dropped[u] for u in marks})
            left={t for t in tx if not tx[t]&purchase}
            assert not left&ns and not any('x' in t for t in left)
            assert len(purchase)<=q+c+d+p+k+e
            candidates={t[1:] for t in left if len(set(t)&H)==2}
            assert candidates<=dropped.keys()-marks
            if not candidates:
                return {marks:1}
            ans=Counter()
            for u in candidates:
                ans.update(restore(marks|{u}))
            return ans
        restore_counts=restore(frozenset())
        marks=only(restore_counts)
        ways=restore_counts[marks]
        Z={dropped[u] for u in marks}
        J=dropped.keys()-fixed-marks
        delta_cover=transversal([t for t in R0 if t<=Z])
        delta=len(delta_cover)
        partial=fixed|marks|(V-Z)
        missed={t for t in tx if not tx[t]&partial}
        head=triangles(J)
        assert missed<=head.keys()|{R[t] for t in R0 if t<=Z}
        repair=transversal(head.values())
        pack=packing(head)
        assert len(pack)==rank(head)
        assert all(not ts[t]&J for t in comp)
        assert len(set().union(*(ts[t] for t in comp|pack)))==3*(r+len(pack))<=3*q
        spoke=partial|delta_cover|repair
        assert spoke<=f|X and all(z&spoke for z in tx.values())
        assert len(spoke)<=q+c+d+p+k+e+delta+len(repair)
        parts_s=(2*m0-b0-k,p-e,2*(q-D-p+g-c),2*(q-r-len(pack)))
        s=sum(parts_s)
        upper=4*q+len(repair)-2*len(pack)+delta-s
        assert upper==2*(q+c+d)+b0+p+k+e+delta+len(repair)
        assert len(bcover)+len(spoke)<=upper
        shape=classify(V,R0,owner,base,f,H,leg,active)
        results.add((d,m0,k,shape,len(marks),ways,delta,parts_s,len(bcover),len(spoke),r,len(pack)))
    assert len(results)==1
    out=only(results)
    if verbose:print(f'{name:16}',q,count,*out)
    return (q,)+out

def classify(V,R0,owner,base,f,H,leg,active):
    requests=defaultdict(dict)
    for v in V:
        a=v[1]
        b=only(set(owner[v])-{a})
        neighbors={only(set(owner[z])-{a}) for z in V if z!=v and frozenset([v,z]) in R0}
        assert len(neighbors)>=2
        for T in set(''.join(f))-H-{v[0]}:
            if T+a not in f or T+b not in f:
                continue
            assert any(base.get(side(b,h))!=T for h in neighbors)
            assert T+a in owner and not (leg[owner[T+a]]-{T+a})&active
            requests[T+a][b]=neighbors
    shapes=[]
    for u in base:
        e,w=sorted(leg[u])
        A,B=requests[e],requests[w]
        if not A or not B:continue
        assert A.keys()==B.keys()
        if len(A)==1:
            shapes.append('common')
            continue
        b,k=sorted(A)
        h=only(A[b]-{k})
        j=only(A[k]-{b})
        assert len(set(u+b+k+h+j))==6
        assert (A,B)==({b:{h,k},k:{b,j}},{b:{j,k},k:{b,h}})
        T=base[u]
        assert T+h not in f and T+j not in f
        m,n=owner[T+b],owner[T+k]
        if m==n:
            shapes.append('paired')
        else:
            assert not (leg[m]-{T+b})&active and not (leg[n]-{T+k})&active
            shapes.append('separate')
    return ','.join(sorted(shapes)) or '-'

if __name__=='__main__':
    for name,args in (author|extra).items():
        audit(name,*args)
