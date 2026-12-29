"""Checks for fund.md. Python 3.10+, assertions enabled."""
from itertools import combinations
from core import edge, sides, triples, packable, rank, optimal, family, OLD, PATHS

assert __debug__

def bundle(*lines):
    return tuple(map(family,lines)) if lines else (set(),)*4

def combine(*graphs):
    return tuple(set.union(*vals) for vals in zip(*graphs))

def ring(a,heads,row,first=None):
    tips=[row+str(i) for i in range(len(heads))]
    if first:
        tips[0]=first
    return ({edge(a,h,t) for h,t in zip(heads,tips)},
            {edge(t,u) for t,u in zip(tips,tips[1:]+tips[:1])},set(),set())

def link(U,V,indices):
    return set(),set(),{edge(U+str(i),V+str(i)) for i in indices},set()

def double(*,incoming='active',pair=True,free=False,near=False,single=False):
    parts=[
        ring('a','sghij','A'),ring('d','sghij','D'),link('A','D',range(2)),
        bundle('acT','','TU',''),
    ]
    if pair:
        parts += [ring('c','sklmn','C'),ring('e','sklmn','E'),link('C','E',range(2))]
    if incoming=='active':
        parts += [ring('y','sopqr','Y','T')]
        if near:
            parts += [ring('f','sopqr','F'),link('Y','F',[1])]
    if incoming=='free':
        parts += [bundle('','','','sT')]
    if free:
        parts += [bundle('','','','aU' if single else 'cU')]
    else:
        parts += [ring('z','abtuv' if single else 'cbtuv','Z','U')]
    return combine(*parts)

def build(graph):
    native,O,M,E=graph
    F=set().union(*map(sides,native))|O|M|E
    H={v for t in F for v in t if v.islower()}
    X={edge('x',v) for v in H}
    return F,H,X

def test_rank(graph):
    native,O,M,E=graph
    F,H,X=build(graph)
    return [len(native)]+[rank(G) for G in (F,F-M,(F-M)|X)]

def check(tag,graph,omit=None):
    native,O,M,E=graph
    q=len(native)
    F,H,X=build(graph)
    assert 'x' not in H and not M&O
    assert packable(native,F-M) and all(len(H.intersection(n))==2 for n in native)
    assert test_rank(graph)==[q]*4
    exterior=set().union(*F)-H
    assert len(set().union(*M))==2*len(M) and set().union(*(M|O))<=exterior
    # Complete the matching by pendant labels, checking no change of triangles.
    more={edge(t,'!'+t) for t in exterior-set().union(*M)}
    assert set().union(*more)-exterior=={'!'+t for t in exterior-set().union(*M)}
    assert triples(F|X|more)==triples(F|X)
    F,M=F|more,M|more
    T,Tx=triples(F),triples(F|X)
    owner={e:n for n in native for e in sides(n)}
    base={n:edge(*H.intersection(n)) for n in native}
    legs={n:sides(n)-{base[n]} for n in native}
    tip={n:next(iter(set(n)-H)) for n in native}
    bases=set(base.values())
    assert bases=={e for e in F if set(e)<=H}
    contacts={t for t in T if len(H.intersection(t))==1}
    label={t:edge(*(set(t)-H)) for t in contacts}
    cl={t:sides(t)-{label[t]} for t in contacts}
    ordinary={t for t in contacts if label[t] not in M}
    active=set().union(*(cl[t] for t in ordinary))
    assert active<=owner.keys() and all(len(legs[n]&active)<=1 for n in native)
    av={n:v for n in native for v in legs[n]&active}
    idle=native-av.keys()
    support=ordinary-(omit or set())
    assert len({label[t] for t in support})==len(support)
    for h in H:
        V=sorted(v for v in active if h in v)
        A=[cl[t] for t in support if h in t]
        for j in range(1,len(V)+1):
            for S in combinations(V,j):
                if any(e<=set(S) for e in A):
                    continue
                assert len(set().union(*(e-set(S) for e in A if e.intersection(S))))>j
    # Derive all demands and check the classification actually used.
    inc={v:{} for n in idle for v in legs[n]}
    for n,v in av.items():
        a,=H.intersection(v)
        b,=set(base[n])-{a}
        for t in T-{n}:
            if base[n] not in sides(t) or len(H.intersection(t))!=2:
                continue
            z,=set(t)-H
            dest=edge(a,z)
            assert dest in owner and not ((legs[owner[dest]]-{dest})&active)
            if dest in inc:
                inc[dest][edge(b,z)]=n
    shapes=[]
    for n in idle:
        u,v=sorted(legs[n])
        if not inc[u] or not inc[v]:
            continue
        assert inc[u].keys()==inc[v].keys() and len(inc[u])<=2
        if len(inc[u])==1:
            shapes.append('common')
            continue
        j,h=sorted(inc[u])
        if owner[j]==owner[h]:
            shapes.append('paired')
        else:
            assert not ((legs[owner[j]]-{j})&active) and not ((legs[owner[h]]-{h})&active)
            shapes.append('split')
    hard={t for t in contacts if label[t] in M and not (cl[t]&active)}
    des=set()
    simple={}   # target leg -> {source: incoming}
    deferred={} # label -> [(contact,remaining leg,source,common incoming,opposite source)]
    two_sided={} # designated waiting or permanent deferred steps
    buy1,buy2=set(),set()
    cases=[]
    for l in sorted(M):
        I={n for n in idle if tip[n] in l}
        L=set().union(*(legs[n] for n in I))
        hits={t for t in hard if label[t]==l}
        good={t for t in hits if not (cl[t]&L)}
        if good or not hits:
            if good:
                des.add(min(good))
            buy2.update(L)
            continue
        if len(I)>=2:
            buy1.add(l)
            buy2.add(l)
            candidates=[n for n in sorted(I) if all(len(inc[v])==2 and
                        inc[v].keys()<=active|L for v in legs[n])]
            if candidates:
                cases.append('skip')
                buy2.update(L-legs[candidates[0]])
            else:
                cases.append('compress')
                for n in I:
                    W=[v for v in sorted(legs[n]) if inc[v]]
                    if len(W)<2:
                        buy2.update(W)
                    else:
                        b,=inc[W[0]].keys()-active if len(inc[W[0]])==2 else inc[W[0]].keys()
                        buy2.add(b)
            continue
        assert len(I)==1
        demand={v:{n:b for b,n in inc[v].items() if b not in active}
                for v in L if inc[v].keys()-active}
        if not demand:
            buy1.add(l)
            buy2.add(l)
        elif len(demand)==1:
            v,=demand
            choices={t for t in hits if v not in cl[t]}
            if choices:
                cases.append('simple')
                des.add(min(choices))
                simple[v]=demand[v]
            else:
                cases.append('same')
                buy1.add(l)
                buy2.add(v)
        else:
            cases.append('defer')
            deferred[l]=[]
            for t in sorted(hits):
                v,=L-cl[t]
                u,=L-{v}
                (n,b),=demand[v].items()
                (z,b2),=demand[u].items()
                assert b==b2
                deferred[l].append((t,v,n,b,z))
    P,W={},{}   # source -> (original target leg, incoming leg)
    def displacements(steps):
        return {owner[b] for v,b in steps.values() if b in owner}
    def stage(steps):
        occupied=set().union(*(cl[t] for t in des))
        B={owner[v] for v in occupied if v in owner}
        L=set().union(*(legs[n]-occupied for n in B))
        assert len(L)==len(B)
        for n,(v,b) in steps.items():
            assert v in L and owner[v] in idle and b not in active
            L.remove(v)
            if b in owner:
                assert owner[b] not in B|idle
                L.add(av[owner[b]])
        assert len(L)==len({next(iter(set(v)-H)) for v in L})
        R={frozenset(cl[t]):t for t in ordinary if cl[t]<=L}
        views=set().union(*R)
        live=H.intersection(set().union(*views))
        blocked={n for n in B-idle if set(av[n])&live}
        return B,R,views,live,blocked
    while True:
        B,R,views,live,blocked=stage(P)
        source=blocked|displacements(P)
        assert (P.keys()|W.keys())<=source
        available=source-P.keys()-W.keys()
        cfg=next(((l,s) for l in sorted(deferred) for s in deferred[l] if s[2] in available),None)
        if cfg:
            l,(t,v,n,b,z)=cfg
            del deferred[l]
            des.add(t)
            W[n]=(v,b)
            two_sided[n]=z
            temp={}
        else:
            eligible={(n,v):b for v in simple.keys()-{u for u,b in P.values()}
                      for n,b in simple[v].items() if n in available}
            match=optimal(eligible,True)
            temp={n:(v,b) for (n,v),b in eligible.items() if frozenset((n,v)) in match}
            assert len(match)==len(temp)
        _,R2,views2,_,_=stage(P|W|temp)
        move={n:(v,b) for n,(v,b) in (W|temp).items() if b not in owner or av[owner[b]] in views2}
        P.update(move)
        W={n:W[n] for n in W.keys()-move.keys()}
        assert R.keys()<=R2.keys()==stage(P)[1].keys()
        if not cfg and not move:
            break
    p,w,l=len(P),len(W),len(temp)
    g=p-len(displacements(P))
    D=len(B)-len(des)
    for lab,choices in deferred.items():
        buy1.add(lab)
        needed={v for t,_,n,b,z in choices if z in available for v in cl[t] if v in inc}
        assert len(needed)<=1
        buy2.update(needed or {lab})
    mandatory=bases|{label[t] for t in des}
    S1=mandatory|buy1|{av[n] for n in native-B-idle-displacements(P|W|temp)}
    S2=mandatory|buy2|{av[n] for n in native-B-idle}
    assert len(S1)+len(S2)<=4*q-2*D-(p-g+w+l)
    Mrow,Crow=optimal(R,True),optimal(R)
    m,k=len(Mrow),len(live)
    assert len(Crow)<=2*m-k
    S1|=Crow
    assert S1<=F and all(sides(t)&S1 for t in Tx)
    S2.update(edge(h,'x') for h in live)
    S2.update(av[n] for n in blocked)
    S2.update(b if n in two_sided else v for n,(v,b) in P.items())
    C=optimal(eligible)
    assert len(C)==l and len(available)==len(blocked)-g-w
    drop={base[n] for n in available-C}
    S2-=drop
    S2|=C-available
    missing={t for t in Tx if not sides(t)&S2}
    J=drop.copy()
    extra={}
    for n,(v,b) in W.items():
        z=two_sided[n]
        ob=edge(*base[z],tip[owner[v]])
        if ob in missing:
            missing.remove(ob)
            for e in (base[owner[v]],base[n]):
                assert e not in J
                extra[e]=b
                J.add(e)
    assert missing==triples(drop)
    head={frozenset(sides(t)):t for t in triples(J)}
    pack,cover=optimal(head,True),optimal(head)
    S2.update(extra.get(e,e) for e in cover)
    assert S2<=F|X and all(sides(t)&S2 for t in Tx)
    permanent={edge(*base[n],tip[owner[v]]) for n,(v,b) in P.items()}
    comparison=(native-B-displacements(P))|des|permanent|{R[e] for e in Mrow}
    assert len(comparison)==q-D+g+m and all(not sides(t)&J for t in comparison)
    assert packable(comparison|{head[t] for t in pack},F) and g+m+len(pack)<=D
    assert len(S1)+len(S2)<=4*q-2*D+2*g+2*m+len(cover)<=4*q+len(cover)-2*len(pack)
    print(tag,'ranks',q,q,q,'shapes',','.join(sorted(shapes)) or '-','policies',','.join(cases) or '-')
    print('  permanent, free, waiting, provisional',p,g,w,l,'obligations',len(extra)//2,
          'base, spoke, comparison, head rank',len(S1),len(S2),len(comparison),len(pack))
    return p,g,w,l,len(extra)//2

def paired(native,extra):
    return combine(bundle(*PATHS,''),ring('e','bhjkz','E'),ring('f','bhjkw','F'),
                  (set(),set(),{edge(h,z+str(i)) for string,z in [('RSLKZ','E'),('UVWYD','F')]
                                for i,h in enumerate(string) if i in [0,1]},set()),bundle(native,'','',extra))

if __name__=='__main__':
    check('two cycles',bundle(*OLD,''))
    check('paired',paired('bkT','aX'))
    check('split',paired('biT klT','aX'))
    check('same',double(pair=False,free=True,single=True))
    check('idle only',double(pair=False,incoming='none',free=True))
    assert check('provisional',double(pair=False,free=True))==(0,0,0,1,0)
    assert check('promote',double(pair=False,near=True,free=True))==(1,0,0,0,0)
    assert check('free',double(incoming='free'))==(1,1,0,0,0)
    assert check('waiting',double())==(0,0,1,0,1)
    assert check('promoted waiting',double(near=True))==(1,0,0,0,0)


    check('compress',combine(double(incoming='free'),bundle('rwT','','','')))
    n,o,m,e=double()
    check('defer unused',(n,o,{z for z in m if 'A' not in z[0]+z[1]},e))
    graph=bundle('abR adS aeT afQ agU ahV aiW cjR ckK clL cmQ cnM coN cpP',
                 'RS ST TQ QU UV VW WR RK KL LQ QM MN NP PR RQ','','')
    check('shared additional label',graph,family('aRQ cRQ'))
