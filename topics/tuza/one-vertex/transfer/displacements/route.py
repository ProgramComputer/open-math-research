"""Rerouted requests to idle owners for route.md, adapted from paired.py, native triangles written head-head-tip."""
ORIGINAL = ('asA atB auC avD awE bsF btG buH bvI bwJ',
            'AB BC CD DE EA FG GH HI IJ JF', 'AF BG CH DI EJ')
OLD = ('dfK dgL dhM diN djO efP egQ ehR eiS ejT',
       'KL LM MN NO OK PQ QR RS ST TP','KP LQ MR NS OT')
STEP1 = ('akU dsU kyW dhV hyX','UV WX','UW VX')
STEP2 = ('dlK esK ltM eqL qtN','KL MN','KM LN')
STEP3 = ('ejO fsO jnQ fiP inR','OP QR','OQ PR')
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from random import Random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'local'))
from rebuild import edge, sides, triples, packable, rank

assert __debug__

def join(*records):
    return tuple(' '.join(row) for row in zip(*records))

def optimal(hyperedges, packing):
    """A maximum matching of hyperedges or a minimum transversal."""
    @lru_cache(None)
    def rec(rem):
        if not rem:
            return frozenset()
        h = min(rem, key=lambda z: tuple(sorted(z)))
        if packing:
            return max(rec(rem-{h}), {h} | rec(frozenset(z for z in rem if z.isdisjoint(h))), key=len)
        return min(({v}|rec(frozenset(z for z in rem if v not in z)) for v in sorted(h)), key=len)
    return rec(frozenset(frozenset(h) for h in hyperedges))

def check(tag, data, extra='', tries=12, retired='', route=''):
    N, O, M, E = [{edge(*s) for s in line.split()} for line in (*data,extra)]
    F = set().union(*map(sides,N)) | O | M | E
    H = {v for e in F for v in e if v.islower()}
    X = {edge(h,'x') for h in H}
    End = set().union(*M)
    assert 'x' not in H and len(End)==2*len(M) and not (End&H) and not (M&O)
    assert packable(N,F-M)
    q = len(N)
    assert [rank(G) for G in (F,F-M,(F-M)|X)] == [q]*3
    T, Tx = triples(F), triples(F|X)
    base = {n:edge(*H.intersection(n)) for n in N}
    tip = {n:next(iter(set(n)-H)) for n in N}
    legs = {n:sides(n)-{base[n]} for n in N}
    owner = {e:n for n in N for e in sides(n)}
    bases = set(base.values())
    assert bases=={e for e in F if set(e)<=H}
    contacts = {t for t in T if len(set(t)&H)==1}
    label = {t:edge(*(set(t)-H)) for t in contacts}
    cl = {t:sides(t)-{label[t]} for t in contacts}
    touch = {t:{owner[e] for e in cl[t] if e in owner} for t in contacts}
    OC = {t for t in contacts if label[t] in O}
    internal = {t for t in OC if set(label[t])<=End}
    active = set().union(*(cl[t] for t in internal))
    active_all = set().union(*(cl[t] for t in OC))
    exposed = {n for n in N if tip[n] in End}
    J = N-exposed
    assert all(len(legs[n]&active_all)<=1 for n in exposed)
    idle = {n for n in exposed if not (legs[n]&active)}
    hard = {t for t in contacts-OC if not (cl[t]&active)}
    alts = {n:{t for t in T-{n} if base[n] in sides(t) and len(set(t)&H)==2} for n in N}
    arrows = {(a,b,label[t],tip[n]) for t in OC for n in touch[t]
              for a in set(t)&H for b in set(base[n])-{a}}
    collisions, inherited = {}, set()
    for (a,b,label1,P),(c,d,label2,Q) in combinations(sorted(arrows),2):
        if b==d and a!=c and label1!=label2 and edge(a,c) in F:
            n = owner[edge(a,c)]
            if n not in exposed or {u for u in H if edge(u,tip[n]) in F}!={a,c}:
                inherited.add(edge(a,c))
        if a==c and b!=d and P in End and Q in End and edge(P,Q) in O and edge(b,d) in F:
            T0 = tip[owner[edge(b,d)]]
            if edge(a,T0) in F:
                collisions[edge(a,P,Q)] = edge(a,T0)

    leaves = {edge(*v) for v in retired.split()}
    assert leaves <= exposed
    parent, leaflabel = {}, {}
    for n in leaves:
        t, = [t for t in internal if n in touch[t]]
        p, = touch[t]-{n}
        assert p not in leaves
        parent[n], leaflabel[n] = p,t
    private = {t for t in internal if sum(label[z]==label[t] for z in internal)==1}
    strict = set(leaves)
    starter = set()
    for n,t in leaflabel.items():
        if t in collisions:
            candidate = [z for z in private if parent[n] in touch[z] and z!=t]
            assert candidate
            starter.add(min(candidate))

    soft = set()
    for t in collisions:
        for n in touch[t]-strict:
            p, = touch[t]-{n}
            if p in strict:
                continue
            if sum(n in touch[z] for z in internal)==1 and sum(p in touch[z] for z in internal)>=2:
                soft.add(n)
                parent[n], leaflabel[n] = p,t
    leaves |= soft
    assert not (leaves&set(parent.values()))

    # Compute clean witnesses without using the eventual assignments.
    W = {}
    for n in N-strict:
        for alt in alts[n]:
            Z, = set(alt)-H
            for a in base[n]:
                b, = set(base[n])-{a}
                for t in internal:
                    if edge(a,tip[n]) not in cl[t] or collisions.get(t)==edge(a,Z):
                        continue
                    partner, = touch[t]-{n}
                    h, = set(base[partner])-{a}
                    W.setdefault((a,b,Z),set()).add((h,label[t]))
    reverse = {tuple(t) for t in route.split()}
    assert reverse<=W.keys()
    receiving = {}
    for a,b,Z in reverse:
        e = edge(b,Z)
        assert e in owner
        n = owner[e]
        assert not any(n in touch[t] for t in (internal if n in exposed else OC))
        assert edge(a,Z) not in active
        assert not any(t in collisions and collisions[t]==edge(a,Z)
                       and owner[edge(a,b)] in touch[t] and not touch[t]&leaves for t in internal)
        assert receiving.setdefault(n,e)==e
    W = {u:v for u,v in W.items() if u not in reverse}
    for a,b,Z in W:
        e = edge(a,Z)
        if owner[e] in receiving:
            assert e==receiving[owner[e]]
    possible = {edge(a,Z) for a,b,Z in W}
    joint = {}
    for n in N:
        Z = tip[n]
        incident = {t for t in OC if n in touch[t]}
        if n not in exposed and incident:
            assert set.intersection(*(sides(t) for t in incident))
        for a in base[n]:
            c, = set(base[n])-{a}
            for b in H:
                A = W.get((a,b,Z),set())
                if not A:
                    continue
                for t in incident:
                    if c not in t or (n in exposed and t not in internal):
                        continue
                    y, = touch[t]-{n}
                    d, = set(base[y])-{c}
                    assert b!=d and any(h!=d for h,_ in A)
                    if n not in exposed and edge(b,d) in bases and tip[owner[edge(b,d)]]==Z:
                        assert not any(v in collisions and a in v and collisions[v]==edge(a,Z)
                                       and owner[edge(a,b)] in touch[v] and not touch[v]&leaves for v in internal)
                for d in H:
                    C = W.get((c,d,Z),set())
                    pairs = [(h,k) for h,R in A for k,Q in C if R!=Q]
                    if not pairs:
                        continue
                    if b!=d:
                        assert any(len({b,d,h,k})==4 for h,k in pairs)
                    else:
                        assert not (incident&internal if n in exposed else incident)
                        for i in (a,c):
                            assert not any(t in collisions and collisions[t]==edge(i,Z) and
                                           owner[edge(i,b)] in touch[t] and not touch[t]&leaves for t in internal)
                        joint.setdefault(n,set()).add(edge(b,Z))

    def run(seed):
        rng = Random(seed)
        def choose(seq):
            return rng.choice(sorted(seq))
        used, blocked, assign, supp, req = set(), set(), {}, set(), {}
        des = set()
        # path links key on sources, values give target, incoming leg, alternate
        paths, immediate = {}, set()
        shield = {}
        forced = []
        waiting = {}
        active_top = {}
        released = 0
        def tail(n):
            e, = legs[n]&active
            a, = H.intersection(e)
            return a
        def support(n):
            if n in strict:
                return
            assert any(n in touch[t] for t in assign.values())
            if n not in soft:
                supp.add(n)
            a = tail(n)
            for alt in alts[n]:
                P, = set(alt)-H
                e = edge(a,P)
                if not any(n in touch[z] and collisions.get(z)!=e for z in assign.values()):
                    continue
                assert e in owner
                b, = set(base[n])-{a}
                if (a,b,P) in reverse:
                    e = edge(b,P)
                req.setdefault(e,set()).add(n)
            assert all(len(legs[v]&req.keys())<=1 for v in N-joint.keys())
            assert all(owner[e] in immediate for t in des for e in cl[t]&req.keys())
        def incoming(u,P):
            b, = set(base[u])-{tail(u)}
            return edge(b,P)
        def flexible(n):
            return n in joint and all(len(req.get(e,set()))<=1 and all(
                incoming(u,tip[n]) in joint[n] for u in req.get(e,set())) for e in legs[n])
        def designate(avail):
            def eligible(e):
                n = owner.get(e)
                if n is None:
                    return True
                if not flexible(n):
                    return e not in req and (n not in idle or bool(legs[n]&req.keys()))
                other, = legs[n]-{e}
                return bool(req.get(other,set())&avail)
            good = {t for t in hard if label[t] not in used and all(eligible(e) for e in cl[t])}
            if not good:
                return False
            t = choose(good)
            des.add(t)
            used.add(label[t])
            blocked.update(touch[t])
            assert len({tip[v] for v in blocked})==len(blocked)
            reserve = touch[t]&{v for v in joint if flexible(v)}
            if reserve:
                forced.append((len(reserve),sum(len(legs[v]&req.keys())==2 for v in reserve)))
            for v in sorted(reserve):
                other, = legs[v]-cl[t]
                u, = req[other]
                e = incoming(u,tip[v])
                assert u in avail and u not in paths and u not in waiting
                if e not in owner:
                    paths[u]=(v,e,edge(*base[u],tip[v]))
                elif e in active:
                    active_top[v]=e
                else:
                    waiting[u]=(v,e,edge(*base[u],tip[v]))
                immediate.add(v)
            for l in sorted({label[z] for z in internal if touch[z]&blocked}):
                if l not in assign:
                    candidates = {z for z in internal if label[z]==l and touch[z]&(blocked-leaves)}
                    if not candidates:
                        candidates = {z for z in internal if label[z]==l and any(
                            parent[n] not in shield for n in touch[z]&blocked&leaves)}
                    if candidates:
                        assign[l]=choose(candidates)
                if l in assign:
                    for n in touch[assign[l]]&blocked&leaves:
                        shield.setdefault(parent[n],n)
            refresh()
            return True
        def refresh():
            for v in sorted({v for z in assign.values() for v in touch[z]}):
                support(v)
        assign.update({label[t]:t for t in starter})
        refresh()
        def displaced(links):
            return {owner[e] for _,e,_ in links.values() if e in owner}
        def targets(links):
            return {v for v,_,_ in links.values()}
        def rows(links,preview=False):
            assert not (targets(links)&(supp|set(shield.values())))
            assert len(targets(links))==len(links)
            assert displaced(links)<=exposed-blocked
            L = {remain[n] for n in blocked-targets(links)}
            for _,e,_ in links.values():
                if e in owner:
                    L.update(legs[owner[e]]-{e})
            assert len({next(iter(set(l)-H)) for l in L})==len(L)
            visible = {t for t in internal if cl[t]<=L}
            if preview:
                for n in sorted(leaves&displaced(links)):
                    if leaflabel[n] in visible:
                        shield.setdefault(parent[n],n)
            return {t for t in visible if not touch[t]&leaves or touch[t]&set(shield.values())}

        history, prior, both_new, later = [], set(), 0, 0
        sponsors, conversions = {}, 0
        while True:
            rem = set().union(*(cl[t] for t in des))
            remain = {n:next(iter(legs[n]-rem)) for n in blocked}
            old = rows(paths)
            assert prior<=old
            preview = rows(paths|waiting,True)
            visible = set().union(*(cl[t] for t in preview))
            now = {u:v for u,v in waiting.items() if legs[owner[v[1]]]&visible}
            if now:
                paths.update(now)
                for u in now:
                    del waiting[u]
                assert rows(paths)==preview
                for t in sorted(preview-old):
                    assert assign.setdefault(label[t],t)==t
                for n in sorted({v for z in assign.values() for v in touch[z]}):
                    support(n)
                prior = preview
                continue
            for u in list(waiting):
                if not flexible(waiting[u][0]):
                    del waiting[u]
                    released += 1
            for v in list(active_top):
                if not flexible(v):
                    del active_top[v]
            live = {a for t in old for a in H.intersection(t)}
            roots = {v for v in blocked&supp if tail(v) in live}
            protected = set(shield.values())
            reserves = set(shield)
            assert not (protected&targets(paths))
            assert old <= set(assign.values())
            listed = (blocked-targets(paths))|displaced(paths)
            for n in set(sponsors)&(listed|reserves):
                conversions += 1
                del sponsors[n]
            count = {v:sum(v in touch[z] for z in assign.values()) for v in supp|soft}
            unresolved = {z for z in assign.values() if z in collisions and not touch[z]&leaves and
                          all(count[n]==1 for n in touch[z]) and set(z)&live and touch[z]&listed}
            restored = {n for n in soft&listed if tail(n) in live and
                        leaflabel[n] in assign.values() and count[parent[n]]==1}
            unlisted = {n for n in soft-listed if parent[n] in listed and tail(n) in live and
                        leaflabel[n] in assign.values() and count[parent[n]]==1}
            assert restored<=protected
            unresolved |= {leaflabel[n] for n in unlisted}
            both = unresolved&old
            for z in unresolved-old:
                v, = touch[z]-listed
                assert sponsors.setdefault(v,z)==z
            for v,z in sponsors.items():
                assert v not in listed
                u, = touch[z]-{v}
                assert u in roots and count[u]==1 and not any(u in touch[t] for t in old)
            center_buy = reserves&listed
            center_swap = {v for v in reserves-listed if tail(v) in live}
            assert {leaflabel[shield[v]] for v in center_buy} <= old
            assert center_buy.isdisjoint({n for z in unresolved for n in touch[z]})
            pool = roots|restored|(displaced(paths)-leaves)|sponsors.keys()|center_swap
            avail = pool-paths.keys()-waiting.keys()
            assert (paths.keys()|waiting.keys())<=(pool|(protected&soft))
            assert avail<=supp|soft
            if designate(avail):
                prior = old
                continue
            options = {}
            for n in avail:
                a = tail(n)
                b, = set(base[n])-{a}
                for v in blocked-supp-targets(paths|waiting)-active_top.keys()-protected:
                    P = tip[v]
                    inc = edge(b,P)
                    alt = edge(a,b,P)
                    if remain[v]==edge(b,P) and (a,b,P) in reverse:
                        assert inc==edge(b,P) and alt in alts[n]
                        inc = edge(a,P)
                    elif remain[v]!=edge(a,P):
                        continue
                    if alt in alts[n] and inc not in active:
                        options[frozenset((n,v))] = (n,(v,inc,alt))
            pairs = optimal(options,True)
            temp = dict(options[pair] for pair in pairs)
            new = rows(paths|waiting|temp,True)
            assert old<=new
            newlegs = set().union(*(cl[t] for t in new))
            promote = {n:step for n,step in (temp|waiting).items() if step[1] not in owner or
                       legs[owner[step[1]]]&newlegs}
            if not promote:
                assert new==old
                break
            history.append(len(promote))
            both_new += sum(touch[t]<=displaced(promote) for t in new-old)
            paths.update(promote)
            for u in promote:
                waiting.pop(u,None)
            assert rows(paths)==new
            for t in sorted(new-old):
                assert assign.setdefault(label[t],t)==t
            for n in sorted({v for z in assign.values() for v in touch[z]}):
                support(n)
            prior = new

        common = {}
        for n in joint:
            if len(legs[n]&req.keys())==2:
                heads = {j for e in legs[n] for u in req[e] for j in set(base[u])-set(base[n])}
                b, = heads
                common[n] = edge(b,tip[n])
                assert n not in (blocked-immediate)|displaced(paths)
                assert common[n] in joint[n]
        # Unexposed payments, requesting source cancellations.
        Jpay = {}
        for n in sorted(J):
            incident = {t for t in OC if n in touch[t]}
            if n in common:
                Jpay[n] = common[n]
            elif legs[n]&req.keys():
                Jpay[n], = legs[n]&req.keys()
            elif incident:
                Jpay[n] = choose(set.intersection(*(sides(t) for t in incident)))
        misses = {t for t in OC-internal if not (sides(t)&set(Jpay.values()))}
        marked, canceled = set(),set()
        for t in misses:
            assert len(touch[t]&J)==2
            for n in touch[t]:
                assert n not in canceled
                canceled.add(n)
                source, = req[Jpay[n]]
                marked.add(source)
        r = len(misses)
        external = {e for n,e in Jpay.items() if n not in canceled} | {label[t] for t in misses}
        assert len(external)<=len(J)-r and len(marked)<=2*r
        assert all(sides(t)&external for t in OC-internal)
        k,p,l,D = len(live),len(paths),len(temp),len(blocked)-len(des)
        g = p-len(displaced(paths))
        own_leaves = {v for v in protected&blocked if tail(v) in live}
        assert len(own_leaves)+len(leaves&displaced(paths))==len(center_buy)+len(center_swap)
        stale=(paths.keys()|waiting.keys())-pool
        assert stale<=protected&soft
        assert len(avail)==len(roots)+len(sponsors)+len(own_leaves)-g-len(waiting)-len(center_buy)+len(restored)+len(stale)
        assert not ((sponsors.keys()|center_swap)&displaced(waiting|temp))
        core = {t for t in old-both if not touch[t]&reserves}
        held = {leaflabel[shield[v]] for v in center_buy}
        centerlegs = {next(iter(legs[v]&active)) for v in center_buy}
        assert not (sponsors.keys()&displaced(waiting|temp))
        special = {a for a in live if not any(a in t for t in core)}
        switched = {n for n in displaced(paths) if tail(n) in special}
        for t in both:
            assert not any(touch[t]&touch[z] for z in old-{t})
        for t in assign.values():
            if t in collisions and not touch[t]&leaves and any(count[n]>1 for n in touch[t]):
                assert collisions[t] in req
                assert owner[collisions[t]] not in canceled
        vc = optimal(options,False)
        assert len(vc)==l
        freeowners = exposed-blocked
        freeflex = {n for n in freeowners if flexible(n)}
        first = set().union(*(legs[n]&(active|req.keys()) for n in freeowners-switched-freeflex))
        spare = {n for n in freeowners&idle if not legs[n]&req.keys()}
        for n in freeflex:
            needed = {e for e in legs[n] if avail&req.get(e,set())}
            if len(needed)==2:
                first.add(common[n])
            elif needed:
                first.update(needed)
            else:
                spare.add(n)
        for t in sorted(contacts-OC):
            if label[t] not in used and not (sides(t)&first):
                assert spare&touch[t]
                first.add(label[t])
        assert len(first)<=len(freeowners-switched)
        dropped = {n for n in avail-vc-marked if tail(n) not in special}
        residual = {base[n] for n in dropped}
        sm = (bases-residual)|used|external|first|{edge('x',a) for a in live-special}
        sm |= {common.get(v,remain[v]) for v in targets(paths)}
        sm |= {remain[v] for v in roots|own_leaves if not set(remain[v])&special}
        sm |= {remain[v] for v in vc&blocked}
        sm |= {collisions[t] for t in unresolved if not set(t)&special}
        sm |= {collisions[leaflabel[n]] for n in restored if tail(n) not in special}
        sm |= optimal((cl[t] for t in both if set(t)&special),False)
        sm |= {e for e in centerlegs if set(e)&special}
        assert all(e in first for e in active_top.values())
        bad = {t for t in Tx if not (sides(t)&sm)}-triples(residual)
        obligation = {}
        for u,(v,inc,alt) in waiting.items():
            Z = tip[v]
            a, = set(base[v])-set(base[u])
            b, = set(base[u])-set(base[v])
            outstanding = edge(a,b,Z)
            if outstanding in bad:
                bad.remove(outstanding)
                assert edge(a,b) in residual and inc==edge(b,Z)
                assert base[v] not in obligation and base[u] not in obligation
                obligation[base[v]]=inc
                obligation[base[u]]=inc
        assert sm<=F|X and not bad and not (residual&obligation.keys())
        enlarged = residual|obligation.keys()
        assert len(sm)<=2*q-D+r+k+p+g+l+len(both)-len(special)+len(waiting)+len(center_buy)
        miss = {t:frozenset(sides(t)) for t in triples(enlarged)}
        hp = optimal(miss.values(),True)
        hc = optimal(miss.values(),False)
        sm |= {obligation.get(e,e) for e in hc}
        assert all(sides(t)&sm for t in Tx)

        # Base cover and simultaneous comparison in F.
        disp = displaced(paths|temp|waiting)
        second = set().union(*(legs[n]&active for n in freeowners-disp))
        second |= {label[t] for t in hard if label[t] not in used}
        assert len(second)<=len(freeowners-disp)
        rowedges = {t:frozenset(cl[t]) for t in old}
        om = optimal((rowedges[t] for t in core|both|held),True)
        bc = optimal((rowedges[t] for t in core|both),False)|centerlegs
        m = len(om)
        assert len(bc)<=2*m-k-len(both)+len(special)-len(center_buy)
        bm = bases|used|external|second|bc
        assert bm<=F|X and all(sides(t)&bm for t in Tx)
        assert len(bm)<=2*q-D-r-p+g-l+2*m-k-len(both)+len(special)-len(center_buy)-len(waiting)
        compare = (N-blocked-displaced(paths)-sponsors.keys()-center_swap)|{leaflabel[shield[v]] for v in center_swap}|des|{t for _,_,t in paths.values()}|set(sponsors.values())
        compare |= {t for t in old if rowedges[t] in om}
        assert not any(sides(t)&enlarged for t in compare)
        compare |= {t for t in miss if miss[t] in hp}
        assert packable(compare,F) and len(compare)==q-D+g+m+len(hp)<=q
        assert len(sm)+len(bm)<=4*q+len(hc)-2*len(hp)
        def rerouted(u,z):
            a = tail(u)
            b, = set(base[u])-{a}
            return (a,b,tip[z[0]]) in reverse and z[1]==edge(a,tip[z[0]])
        return len(reverse),sum(rerouted(u,z) for u,z in paths.items()),sum(rerouted(u,z) for u,z in temp.items()),r,len(paths),len(miss),len(compare),len(sm),len(bm)

    outcomes = sorted({run(seed) for seed in range(tries)})
    print(tag,'ranks',q,q,q,'old exclusions',sorted(''.join(e) for e in inherited))
    for out in outcomes:
        print('  reroutes, promoted, provisional, misses, steps, claims, packing, spoke, base', *out)
    return outcomes




if __name__=='__main__':
    base = 'abR ahP bcS ckQ acT ghW gkV'
    check('unexposed common owner',(base,'RP SQ WV','RS PW QV'),'bT')
    check('exposed common owner',(base,'RP SQ WV','RS PW QV TU'),'bT')
    check('hard label with idle partner',(base+' ayU','RP SQ WV','RS PW QV TU'),'bT')
    check('rank-nine boundary',(base+' ayU yzJ','RP SQ WV UJ','RS PW QV TU JF'),'bT')
    check('extra head, no alternate',(base,'RP SQ WV','RS PW QV TU'),'yT')
    check('paired regression',join(ORIGINAL,('akR alS klT','RS','RU SV')),'aT kU')
    check('path regression',join(ORIGINAL,STEP1,STEP2,STEP3))
    check('exterior regression',join(ORIGINAL,OLD,('acU cdV dsU afV','UV','')))
    check('early designation',(base+' ayU yzJ dbA ebB dnC enD',
          'RP SQ WV UJ AC BD','RA SB PW QV TU JF CD'),'bT',tries=80)
    first = ('abR ahP bcS ckQ acT bjI jzJ cvG cwH gvK gwL',
             'RP SQ IJ GH KL','SI RQ PJ GK HL')
    second = ('alA amB dlC dnD adU flE fnF','AB CD EF','CE DF AO BV')
    check('two immediate steps',join(first,second,('','','TU')),'bT lU')
    check('reviewer simultaneous steps',('cbS cdE ceF abR ajP aqI idA ieB ijC iqD acT akK alL kmM mnN amU olO onQ',
          'SE EF RP PI AB CD KL MN OQ','SR AE BF PC ID KM LO NQ TU'),'bT kU',tries=80)

    for role,nat,ord0,match in [('idle','bfT','',''),('active opposite','bfT fsK','TK','KL'),
                                ('active incoming','bfT bsK','TK','KL')]:
        check(role,(base+' ayU yzJ '+nat,'RP SQ WV UJ '+ord0,'RS PW QV TU JF '+match))
    check('waiting promotion',(base+' ayU yzJ bfT fsK sdL dmM',
          'RP SQ WV UJ TK LM','RS PW QV TU JF KL MN'))
    check('waiting release',('abR ajV adP ahQ ckP cbQ acT alA amB olC omD cyU yzI diT bfT',
          'RV PQ AB CD UI','RZ VW PX QY TU AC BD IF'),'dX bZ',tries=80)

    starters = (ORIGINAL[0].replace('b','e'),ORIGINAL[1],ORIGINAL[2])
    one=('abR ahS acT chV bjT','RS TV','RP SQ TU VK')
    many=('abR ahS acT chV bjT adL afM fhN dgM','RS TV SL MN','RP SQ TU VK LY MZ NO')
    check('opposite retire',join(starters,one),'bP',retired='abR')
    check('two opposite retirements',join(starters,many),'bP dY',retired='abR adL')
    check('dirty leaf',('abR ahS akP cbD ckE bhT acT hfW fgX','RS RP DE WX','RD SW PE XY'),retired='ahS')

    check('displaced leaf',join(ORIGINAL,STEP1),retired='dsU')
    check('retired target',join(ORIGINAL,STEP1,('alK amL','UK KL','KO LP')),
          'mP',retired='akU amL dsU')
    check('guarded bypass',join(ORIGINAL,STEP1,('alV','','')),retired='akU')
    check('bypass, reserved target',join(ORIGINAL,STEP1,('alV amL','VL','LP')),
          'mP',retired='akU amL dsU')

    check('dirty, no starter',('abR ahS akP cbD ckE bhT acT hfW fgX','RS RP DE WX','RD SW PE XY'))
    check('dirty, no private label',('abR ahS akP cbD ckE bhT acT hfW fgX ifR ijP','RS RP DE WX','RD SW PE XY'))

    Z=('akR alS klT amP anT','RS RP','RU SV PW')
    check('sole, unlisted center',join(ORIGINAL,Z),'lV')
    C=('akR alS klT amP anT gjP gfR koU otL','RS RP UL','RU SV PW LZ')
    check('sole or resolved, both listed',join(ORIGINAL,C),'jW lV',tries=60)
    check('sole or resolved, unlisted leaf',join(ORIGINAL,C),'jW',tries=60)
    A=tuple(s.replace('s','n') for s in ORIGINAL)
    Y=('aeR asS esT azP arT dzQ','RS RP','RL SM PQ')
    K=('akU dsU kyW blV dtV lyX','UV WX','UW VX')
    check('unresolved outgoing',join(A,K,Y),'sM')
    check('retirement after outgoing',join(A,K,Y),'sM sQ')
    check('external cancellation',join(ORIGINAL,OLD,('acU cdV dsU afV adW','UV AW','WX')),'dX')

    # The hypothetical second internal witness would contradict rank.
    native = {edge(*n) for n in 'abR ahS ajD cbD ckS bhT acT'.split()}
    G = set().union(*map(sides,native))|{edge(*e) for e in 'RS DS'.split()}
    H = {h for n in native for h in n if h.islower()}
    X = {edge(h,'x') for h in H}
    augmentation = {edge(*n) for n in 'aRS cDS abD ahT cbT ajx bhx ckx'.split()}
    assert packable(native,G) and packable(augmentation,G|X)
    print('extra witness, native and explicit augmentation',len(native),len(augmentation))

    check('active opposite, no retirement',join(starters,one),'bP',route='abT')
    check('two active opposites',join(starters,many),'bP dY',route='abT adM')
    C=('abR ahS ajB bjT acT chV','RS RB TV','RP SQ BK TU VL')
    check('paired active opposite',C,route='abT')
    D=('abR adS akU cbV cdP ckQ acT beT dfT','RS RU PV PQ','RE SJ UK VL PM QN TZ')
    check('two competing outside heads',D,route='abT cbT')

    cross=('abR ahS acT chV bjT jyU ymL','RS TV UL','RP SQ TU VK LN')
    check('cross-row provisional',join(starters,cross),'bP',route='abT')
    check('cross-row permanent',join(starters,cross,('hnK npM','KM','MW')),'bP',route='abT')
    E=('abR ahS ajN bjT acT chV jyU ymL hnK npO','RS RN TV UL KO','RP SQ TU VK LW OY NZ')
    check('paired cross-row permanent',join(starters,E),'bP',route='abT')
