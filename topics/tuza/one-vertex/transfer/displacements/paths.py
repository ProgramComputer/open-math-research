"""Illustrations for paths.md, native triangles written head-head-tip."""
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

def check(tag, data, extra='', tries=12):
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
    for (a,b,label1,P),(c,d,label2,Q) in combinations(sorted(arrows),2):
        if b==d and a!=c and label1!=label2 and edge(a,c) in F:
            n = owner[edge(a,c)]
            assert n in exposed and {u for u in H if edge(u,tip[n]) in F}=={a,c}
        if a==c and b!=d and P in End and Q in End and edge(P,Q) in O and edge(b,d) in F:
            assert edge(a,tip[owner[edge(b,d)]]) not in F

    def run(seed):
        rng = Random(seed)
        def choose(seq):
            return rng.choice(sorted(seq))
        used, blocked, assign, supp, req = set(), set(), {}, set(), {}
        des = set()
        # path links key on sources, values give target, incoming leg, alternate
        paths = {}
        def tail(n):
            e, = legs[n]&active
            a, = H.intersection(e)
            return a
        def support(n):
            if n in supp:
                return
            assert any(n in touch[t] for t in assign.values())
            supp.add(n)
            a = tail(n)
            for alt in alts[n]:
                P, = set(alt)-H
                e = edge(a,P)
                assert e in owner
                req.setdefault(e,set()).add(n)
            assert all(len(legs[v]&req.keys())<=1 for v in N)
            assert not any(cl[t]&req.keys() for t in des)
        def close():
            while True:
                good = {t for t in hard if label[t] not in used and not (cl[t]&req.keys()) and
                        all(legs[v]&req.keys() for v in touch[t]&idle)}
                if not good:
                    return
                t = choose(good)
                des.add(t)
                used.add(label[t])
                blocked.update(touch[t])
                assert len({tip[v] for v in blocked})==len(blocked)
                for l in sorted({label[z] for z in internal if touch[z]&blocked}):
                    if l not in assign:
                        assign[l] = choose([z for z in internal if label[z]==l and touch[z]&blocked])
                for v in sorted({v for z in assign.values() for v in touch[z]&blocked}):
                    support(v)
        def displaced(links):
            return {owner[e] for _,e,_ in links.values() if e in owner}
        def targets(links):
            return {v for v,_,_ in links.values()}
        def rows(links):
            assert not (targets(links)&supp)
            assert len(targets(links))==len(links)
            assert displaced(links)<=exposed-blocked
            L = {remain[n] for n in blocked-targets(links)}
            for _,e,_ in links.values():
                if e in owner:
                    L.update(legs[owner[e]]-{e})
            assert len({next(iter(set(l)-H)) for l in L})==len(L)
            return {t for t in internal if cl[t]<=L}

        history, prior, both_new, later = [], set(), 0, 0
        while True:
            before = len(des)
            close()
            if paths:
                later += len(des)-before
            rem = set().union(*(cl[t] for t in des))
            remain = {n:next(iter(legs[n]-rem)) for n in blocked}
            old = rows(paths)
            assert prior<=old
            live = {a for t in old for a in H.intersection(t)}
            roots = {v for v in blocked&supp if tail(v) in live}
            avail = (roots|displaced(paths))-paths.keys()
            assert avail<=supp
            options = {}
            for n in avail:
                a = tail(n)
                b, = set(base[n])-{a}
                for v in blocked-supp-targets(paths):
                    P = tip[v]
                    inc = edge(b,P)
                    alt = edge(a,b,P)
                    if remain[v]==edge(a,P) and alt in alts[n] and inc not in active:
                        options[frozenset((n,v))] = (n,(v,inc,alt))
            pairs = optimal(options,True)
            temp = dict(options[pair] for pair in pairs)
            new = rows(paths|temp)
            assert old<=new
            newlegs = set().union(*(cl[t] for t in new))
            promote = {n:step for n,step in temp.items() if step[1] not in owner or
                       legs[owner[step[1]]]&newlegs}
            if not promote:
                assert new==old
                break
            history.append(len(promote))
            both_new += sum(touch[t]<=displaced(promote) for t in new-old)
            paths.update(promote)
            assert rows(paths)==new
            for t in sorted(new-old):
                assert assign.setdefault(label[t],t)==t
            for n in sorted(displaced(promote)):
                support(n)
            prior = new

        # Unexposed payments, requesting source cancellations.
        Jpay = {}
        for n in sorted(J):
            incident = {t for t in OC if n in touch[t]}
            if legs[n]&req.keys():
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
        assert len(avail)==len(roots)-g
        vc = optimal(options,False)
        assert len(vc)==l
        freeowners = exposed-blocked
        first = set().union(*(legs[n]&(active|req.keys()) for n in freeowners))
        for t in sorted(contacts-OC):
            if label[t] not in used and not (sides(t)&first):
                assert any(n in idle and not (legs[n]&req.keys()) for n in touch[t])
                first.add(label[t])
        assert len(first)<=len(freeowners)
        dropped = avail-vc-marked
        residual = {base[n] for n in dropped}
        sm = (bases-residual)|used|external|first|{edge('x',a) for a in live}
        sm |= {remain[v] for v in (roots|targets(paths)|(vc&blocked))}
        assert sm<=F|X and {t for t in Tx if not (sides(t)&sm)}==triples(residual)
        assert len(sm)<=2*q-D+r+k+p+g+l
        miss = {t:frozenset(sides(t)) for t in triples(residual)}
        hp = optimal(miss.values(),True)
        hc = optimal(miss.values(),False)
        sm |= hc
        assert all(sides(t)&sm for t in Tx)

        # Base cover and simultaneous comparison in F.
        disp = displaced(paths|temp)
        second = set().union(*(legs[n]&active for n in freeowners-disp))
        second |= {label[t] for t in hard if label[t] not in used}
        assert len(second)<=len(freeowners-disp)
        rowedges = {t:frozenset(cl[t]) for t in old}
        om = optimal(rowedges.values(),True)
        bc = optimal(rowedges.values(),False)
        m = len(om)
        assert len(bc)<=2*m-k
        bm = bases|used|external|second|bc
        assert bm<=F|X and all(sides(t)&bm for t in Tx)
        assert len(bm)<=2*q-D-r-p+g-l+2*m-k
        compare = (N-blocked-displaced(paths))|des|{t for _,_,t in paths.values()}
        compare |= {t for t in old if rowedges[t] in om}
        assert not any(sides(t)&residual for t in compare)
        compare |= {t for t in miss if miss[t] in hp}
        assert packable(compare,F) and len(compare)==q-D+g+m+len(hp)<=q
        assert len(sm)+len(bm)<=4*q+len(hc)-2*len(hp)
        return tuple(history),later,both_new,g,l,r,len(miss),len(hp),len(compare),len(sm),len(bm)

    outcomes = sorted({run(seed) for seed in range(tries)})
    print(tag,'ranks',q,q,q)
    for out in outcomes:
        print('  promotions, later labels, joint, free, provisional, misses, claims, head rank, packing, spoke, base', *out)
    return outcomes

if __name__=='__main__':
    check('permanent chain',join(ORIGINAL,STEP1,STEP2,STEP3))
    check('free end',join(ORIGINAL,STEP1,('dlK ltM tqN eqL','MN','KM LN')),'sK')
    check('isolated end',join(ORIGINAL,STEP1,('dlK ltM tqN eqL esK','MN','KM LN')))
    other = ('ftK fjL fnM fiN frO gtP gjQ gnR giS grT',OLD[1],OLD[2])
    check('joint promotion',join(ORIGINAL,other,('akU dsU kyW flV dtV lyX','UV WX','UW VX')))
    check('overlap',join(ORIGINAL,OLD,('akU dlV dsU afV kyW lzX ynZ zoZ','UV WZ XZ','UW VX ZY')))
    check('marks',join(ORIGINAL,OLD,('acU cdV dsU afV','UV','')))
    check('head triangles',('abR bcP acV adS bdT ceW bfA cgB ahC ehD fyE gyF fzI gzJ',
                            'RS PT VW AE EI BJ FJ CD','ST AR BP CV DW EF IJ'))
    head = ('abR bjP acV adS bdT ceW bfA jgB ahC ehD fyE gyF fzI gzJ',
            'RS PT VW AE EI BJ FJ CD','AR BP CV DW EF IJ')
    tail = ('ikS kyL dyM idK ilN imO inQ pdU plX pmY pnZ',
            'LM KN NO OQ QK UX XY YZ ZU','SL TM KU NX OY QZ')
    trial = check('displaced base in a head triangle',join(head,tail))
    assert trial==[((1,),0,0,0,0,0,1,1,25,49,48)]
