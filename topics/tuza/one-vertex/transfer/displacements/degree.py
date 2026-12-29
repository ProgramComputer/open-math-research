"""Checks for degree.md. Python 3.10+, assertions enabled."""
from fund import (bundle, double, paired, build, test_rank,
                  edge, sides, triples, packable, optimal, OLD)
from shared import gain

assert __debug__

def check(tag,graph):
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
    adj={v:set().union(*(cl[t]-{v} for t in ordinary if v in cl[t])) for v in active}
    assert all(len(adj[v])>=2 for v in active)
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
    marked=set()
    ignored=set()
    for n in idle:
        u,v=sorted(legs[n])
        if not inc[u] or not inc[v]:
            continue
        assert inc[u].keys()==inc[v].keys() and len(inc[u])<=4
        if len(inc[u])>2:
            emitters=set(inc[u].values())|set(inc[v].values())
            assert all(b in owner for b in inc[u])
            if len(inc[u])==4 and len({owner[b] for b in inc[u]})==2:
                assert len(emitters)==8
                assert all(len(adj[av[t]])==2 and all(owner[w] in emitters for w in adj[av[t]])
                           for t in emitters)
                marked.update(emitters)
                ignored.update([u,v])
                shapes.append('marked')
            else:
                assert all(b in active or owner[b] in idle for b in inc[u])
                shapes.append('larger')
            continue
        if len(inc[u])==1:
            shapes.append('common')
            continue
        j,h=sorted(inc[u])
        if owner[j]==owner[h]:
            shapes.append('paired')
        else:
            assert not ((legs[owner[j]]-{j})&active) and not ((legs[owner[h]]-{h})&active)
            shapes.append('split')
    for v in ignored:
        inc[v].clear()
    for n,v in av.items():
        if n in marked:
            continue
        a,=H.intersection(v)
        for t in T-{n}:
            if base[n] in sides(t) and len(H.intersection(t))==2:
                z,=set(t)-H
                assert owner[edge(a,z)] not in marked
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
            candidates=[n for n in sorted(I) if all(len(inc[v])>=2 and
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
                assert all(not inc[u] for u in L-{v})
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
        R={frozenset(cl[t]):t for t in ordinary if cl[t]<=L and all(owner[v] not in marked for v in cl[t])}
        Q={frozenset(cl[t]):t for t in ordinary if cl[t]<=L and all(owner[v] in marked for v in cl[t])}
        views=set().union(*R)
        live=H.intersection(set().union(*views))
        blocked={n for n in B-idle-marked if set(av[n])&live}
        return B,R,views,live,blocked,Q
    while True:
        B,R,views,live,blocked,Q0=stage(P)
        source=blocked|(displacements(P)-marked)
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
        _,R2,views2,_,_,Q1=stage(P|W|temp)
        move={n:(v,b) for n,(v,b) in (W|temp).items() if b not in owner or
              av[owner[b]] in views2 or (n in temp and owner[b] in marked)}
        P.update(move)
        W={n:W[n] for n in W.keys()-move.keys()}
        assert R.keys()<=R2.keys()==stage(P)[1].keys()
        if not cfg and not move:
            break
    p,w,l=len(P),len(W),len(temp)
    g=p-len(displacements(P))
    D=len(B)-len(des)
    suppressed=marked&displacements(P)
    s=len(suppressed)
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
    M0,C0=optimal(Q0,True),optimal(Q0)
    M1,C1=optimal(Q1,True),optimal(Q1)
    m0,m1=len(M0),len(M1)
    assert len(C0)==m0 and len(C1)==m1
    S1|=Crow|C1
    S2-={av[n] for n in suppressed}
    S2|=C0
    assert S1<=F and all(sides(t)&S1 for t in Tx)
    S2.update(edge(h,'x') for h in live)
    S2.update(av[n] for n in blocked)
    S2.update(b if n in two_sided else v for n,(v,b) in P.items())
    C=optimal(eligible)
    assert len(C)==l and len(available)==len(blocked)-g-s-w
    drop={base[n] for n in available-C}
    S2-=drop
    S2|=C-available
    missing={t for t in Tx if not sides(t)&S2}
    unpaid={}
    for n,(v,b) in sorted(W.items()):
        z=two_sided[n]
        ob=edge(*base[z],tip[owner[v]])
        if ob in missing:
            missing.remove(ob)
            assert base[z] in drop
            unpaid.setdefault(base[z],edge(*set(base[z]).union(base[n])))
    assert missing==triples(drop)
    r=len(unpaid)
    J=drop-unpaid.keys()
    head={frozenset(sides(t)):t for t in triples(J)}
    pack,cover=optimal(head,True),optimal(head)
    S2.update(unpaid)
    S2|=cover
    assert S2<=F|X and all(sides(t)&S2 for t in Tx)
    def compare(steps,additional,value):
        alt={edge(*base[n],tip[owner[v]]) for n,(v,b) in steps.items()}
        comparison=(native-B-displacements(steps))|des|alt|{R[e] for e in Mrow}|additional
        assert len(comparison)==q-D+g+m+value and all(not sides(t)&J for t in comparison)
        assert packable(comparison|{head[t] for t in pack},F) and g+m+value+len(pack)<=D
    compare(P,{Q0[e] for e in M0}|set(unpaid.values()),m0+r)
    compare(P|W,{Q1[e] for e in M1},m1)
    assert len(S1)+len(S2)<=4*q-2*D+2*g+2*m+m0+m1+r+len(cover)<=4*q+len(cover)-2*len(pack)
    print(tag,'ranks',q,q,q,'shapes',','.join(sorted(shapes)) or '-','policies',','.join(cases) or '-')
    print('  permanent, marked permanent, free, waiting, provisional',p,s,g,w,l,
          'marked matches',m0,m1,'restored',r,'base, spoke',len(S1),len(S2))
    return s,w,m0,m1,r
N='abB ahH akK ajJ cbR ckS chU cjV acT bjT '
O='BH HK KJ JB RS SU UV VR '

def exchanges():
    # Lemma 2, using U as the second-row tip.
    del1='ahH akK acT bjT chU cjV'
    add1='aHK cUV ahT cjT xak xbj xch'
    n=gain(N,O,del1,add1,'hT')
    n+=gain(N+'hiT iuP',O+'TP',del1+' hiT iuP',add1+' iTP xiu')
    n+=gain(N+'hiT juP',O+'TP','abB ahH cbR ckS acT bjT hiT juP',
            'aBH cRS jTP ahT cbT xab xck xhi xju')
    # Lemma 3, each in the free and packed cases.
    del2='abB ahH cbR cjV acT bjT'
    add2='aBH cRV cbB abT cjT xah xbj'
    n+=gain(N+'hkT',O,del2,add2,'cB')
    n+=gain(N+'hkT czB',O,del2+' czB',add2+' xcz')
    del3='azA alL abB acT bjT chU cjV'
    add3='aAL cUV azB abT cjT xal xbj xch'
    n+=gain(N+'hkT azA alL',O+'AL',del3,add3,'zB')
    n+=gain(N+'hkT azA alL ziB',O+'AL',del3+' ziB',add3+' xzi')
    print('local augmentations',n)

if __name__=='__main__':
    exchanges()
    check('old cycles',bundle(*OLD,''))
    check('paired paths',paired('bkT','aX'))
    check('split paths',paired('biT klT','aX'))
    check('simple provisional',double(pair=False,free=True))
    check('unmarked permanent',double(pair=False,free=True,near=True))
    check('waiting with obligation',double())
    check('waiting promoted',double(near=True))
    check('free promotion',double(incoming='free'))
    check('three incoming',bundle(N+'hiT',O,'TZ','aZ'))
    check('four, split incoming',bundle(N+'hiT klT',O,'TZ','aZ'))
    check('four, active pairs',bundle(N+'hkT juP jvQ jwD kmE knF koG',
                                     O+'TP PD DQ QT TE EG GF FT','BR KS TZ','cZ'))
    check('four, both rows live before marking',bundle(N+'hkT',O,'BR HU KS',''))
    simple=bundle(N+'hkT ziB zbA zlL zeM zoO fbW flX feY foZ',
                  O+'AL LM MO OA WX XY YZ ZW','AW LX BN JV','iN')
    assert check('simple into marked cycle',simple)==(1,0,1,1,0)
    waiting=bundle(N+'hkT ziB zaA zbD zhL zjF iaI ibY ijW ihZ zrM ipN gbE gjP giQ gmG',
                   O+'LA AD DF WI IY YZ FM ML WN NZ EP PQ QG GE','DE FP BQ JV','')
    assert check('waiting into marked cycle',waiting)==(0,1,0,1,0)
