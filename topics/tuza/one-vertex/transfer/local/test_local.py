"""Exercise the local designation proof with no external packages.

Each input is a list of native triangles, ordinary labels, matching
labels, and any remaining legs. See rebuild.py for the rank algorithm.
"""
from functools import lru_cache
from random import Random
from rebuild import edge, sides, triples, rank, packable

assert __debug__


def words(line):
    return {edge(*s) for s in line.split()}


def matching(G):
    # Exact matching dynamic program, without loops.
    @lru_cache(None)
    def rec(rem):
        if not rem:
            return set()
        u = min(min(e) for e in rem)
        opt = rec(frozenset(e for e in rem if u not in e))
        for e in sorted(rem):
            if u in e:
                alt = {e} | rec(frozenset(v for v in rem if set(v).isdisjoint(e)))
                if len(alt) > len(opt):
                    opt = alt
        return opt
    return rec(frozenset(G))


def small_cover(G):
    @lru_cache(None)
    def rec(rem):
        if not rem:
            return set()
        return min(({u}|rec(frozenset(e for e in rem if u not in e))
                    for u in min(rem)),key=len)
    return rec(frozenset(G))


def check(tag, native, ordinary, matching_labels, extra='', *, local=True, tries=20):
    N, O, M = map(words,(native,ordinary,matching_labels))
    F = set().union(*map(sides,N)) | O | M | words(extra)
    H = {v for e in F for v in e if v.islower()}
    assert 'x' not in H
    X = {edge(h,'x') for h in H}
    packed = {e:n for n in N for e in sides(n)}
    base = {n:edge(*H.intersection(n)) for n in N}
    tip = {n:next(iter(set(n)-H)) for n in N}
    legs = {n:sides(n)-{base[n]} for n in N}
    bases = set(base.values())
    assert all(len(b)==2 for b in bases) and len(bases)==len(N)
    assert not triples(bases) and all(set(e).isdisjoint(H) for e in M|O)
    endpoints = set().union(*M)
    assert len(endpoints)==2*len(M)
    assert packable(N,F-M)
    q = len(N)
    ranks = [rank(G) for G in (F,F-M,(F-M)|X)]
    assert ranks == [q]*3, (tag, ranks)
    triangles = triples(F)
    C = {t for t in triangles if len(H.intersection(t))==1}
    lab = {t:edge(*(set(t)-H)) for t in C}
    cl = {t:sides(t)-{lab[t]} for t in C}
    Ocontacts = {t for t in C if lab[t] not in M}
    hard_pool = C-Ocontacts
    exposed = {n for n in N if not local or tip[n] in endpoints}
    J = N-exposed
    full_active = set().union(*(cl[t] for t in Ocontacts))
    assert all(len(legs[n] & full_active)<=1 for n in exposed)
    internal = {t for t in Ocontacts if not local or set(lab[t])<=endpoints}
    active = set().union(*(cl[t] for t in internal))
    Idle = {n for n in exposed if not legs[n]&active}
    hard = {t for t in hard_pool if not (cl[t]&active)}
    contact_owners = {t:{packed[e] for e in cl[t] if e in packed} for t in C}
    incident = {n:{t for t in Ocontacts if n in contact_owners[t]} for n in N}
    alts = {n:{t for t in triangles-{n} if base[n] in sides(t)} for n in N}
    allplus = triples(F|X)
    rows = set().union(*(set(t)&H for t in Ocontacts))
    forced_fail = [t for t in hard_pool if
                   all(set(base[n])<=rows for n in contact_owners[t]) and
                   all(set(v)&rows for v in hard_pool if lab[t]==lab[v])]
    print(tag,'ranks',*ranks,'old row test forced failures',len(forced_fail),
          'unexposed double owners',sum(len(legs[n]&full_active)==2 for n in J))

    def iscover(buy):
        return buy<=F|X and all(sides(t)&buy for t in allplus)

    def run(seed):
        rng = Random(seed)
        choose = lambda s: rng.choice(sorted(s))
        W, used, B, assigned, S, req, directors = set(),set(),set(),{},set(),set(),{}
        delayed = 0
        while True:
            good = [t for t in hard if lab[t] not in used and not (cl[t]&req)
                    and all(legs[n]&req for n in contact_owners[t]&Idle)]
            if not good:
                break
            t = choose(good)
            delayed += int(bool(contact_owners[t]&Idle))
            W.add(t)
            used.add(lab[t])
            B |= contact_owners[t]
            for l in sorted({lab[v] for v in internal if B&contact_owners[v]}):
                if l not in assigned:
                    assigned[l] = choose([v for v in internal if lab[v]==l and B&contact_owners[v]])
            NS = {n for t0 in assigned.values() for n in contact_owners[t0]} & B
            assert S<=NS
            for n in sorted(NS-S):
                (act,) = legs[n]&active
                a, = H.intersection(act)
                for alt in alts[n]:
                    T, = set(alt)-H
                    e = edge(a,T)
                    assert e in packed
                    req.add(e)
                    directors.setdefault(e,set()).add(n)
            S = NS
            assert all(len(req&legs[n])<=1 for n in N)
            assert not any(req&cl[t0] for t0 in W)
        h,w = len(B),len(W)
        assert len({tip[n] for n in B})==h
        remain = {n:next(iter(legs[n]-set().union(*(cl[t] for t in W)))) for n in B}
        def row_graph(V):
            return {edge(*list(cl[t])) for t in internal if cl[t]<=V}
        old = row_graph(set(remain.values()))
        live = set().union(*(H.intersection(e[0]) for e in old))
        assert all(packed[l] in S for e in old for l in e)
        # Ordinary contacts at unexposed owners are settled before the row step.
        Jpay = {}
        for n in sorted(J):
            if legs[n]&req:
                Jpay[n] = next(iter(legs[n]&req))
            elif incident[n]:
                Jpay[n] = choose(set.intersection(*(sides(t) for t in incident[n])))
        payments = set(Jpay.values())
        missed = {t for t in Ocontacts-internal if not (sides(t)&payments)}
        marked, cancels = set(),set()
        for t in missed:
            assert len(contact_owners[t]&J)==2
            for n in contact_owners[t]:
                assert n not in cancels
                cancels.add(n)
                src, = directors[Jpay[n]]
                marked.add(src)
        Jbuy = {e for n,e in Jpay.items() if n not in cancels} | {lab[t] for t in missed}
        r = len(missed)
        assert len(Jbuy)<=len(J)-r and len(marked)<=2*r
        assert all(sides(t)&Jbuy for t in Ocontacts-internal)
        # Graph of one-step transitions, keyed by owner pairs.
        left = {n for n in S if live.intersection(remain[n])}
        A = {}
        for n in left-marked:
            a, = H.intersection(remain[n])
            b, = set(base[n])-{a}
            for u in B-S:
                p = tip[u]
                alt = edge(a,b,p)
                if remain[u]==edge(a,p) and alt in alts[n] and edge(b,p) not in active:
                    A[edge(n,u)]=(u,alt,edge(b,p))
        pairs, vc = matching(set(A)),small_cover(set(A))
        p = len(pairs)
        assert p==len(vc)
        chosen = {A[e][0] for e in pairs}
        disp = {packed[A[e][2]] for e in pairs if A[e][2] in packed}
        g = sum(A[e][2] not in packed for e in pairs)
        assert disp<=exposed-B and len(disp)==p-g
        newlegs = {remain[n] for n in B-chosen}
        for e in pairs:
            bP = A[e][2]
            if bP in packed:
                newlegs |= legs[packed[bP]]-{bP}
        new = row_graph(newlegs)
        assert old<=new
        match, cover = matching(new),small_cover(new)
        k,m = len(live),len(match)
        assert len(cover)<=2*m-k
        comp = (N-B-disp)|W|{A[e][1] for e in pairs}
        comp |= {t for t in internal if edge(*list(cl[t])) in match}
        assert packable(comp,F) and len(comp)==q-h+w+g+m<=q

        # Build and verify both covers in the full graph.
        unblocked = exposed-B
        first = set().union(*(legs[n]&(active|req) for n in unblocked))
        late = 0
        for t in sorted(hard_pool):
            if lab[t] in used or sides(t)&first:
                continue
            assert any(n in Idle and not (legs[n]&req) for n in contact_owners[t])
            first.add(lab[t])
            late += 1
        assert len(first)<=len(unblocked)
        dropped = left-marked-vc
        spoke = (bases-{base[n] for n in dropped}) | used | Jbuy | first
        spoke |= {edge(a,'x') for a in live} | {remain[n] for n in left|vc}
        assert iscover(spoke) and len(spoke)<=2*q-h+w+r+k+p
        second = set().union(*(legs[n]&active for n in unblocked-disp))
        second |= {lab[t] for t in hard if lab[t] not in used}
        assert len(second)<=len(unblocked-disp)
        basebuy = bases|used|Jbuy|second|cover
        assert iscover(basebuy) and len(basebuy)<=2*q-h+w-r-p+g+2*m-k
        assert len(spoke)+len(basebuy)<=4*q-g
        return w,delayed,late,r,p,g,len(spoke),len(basebuy)
    outcomes = sorted({run(i) for i in range(tries)})
    for out in outcomes:
        print('  w, delayed, idle label, r, p, g, spoke, base',*out)
    return outcomes


A = 'asA atB auC avD awE bsF btG buH bvI bwJ '
B = 'dfK dgL dhM diN djO efP egQ ehR eiS ejT '
L = 'AB BC CD DE EA FG GH HI IJ JF '
R = 'KL LM MN NO OK PQ QR RS ST TP '
M = 'AF BG CH DI EJ '
P = 'KP LQ MR NS OT '

if __name__ == '__main__':
    check('one leg',A+'akU dsU kyW ytZ srK sjL', L+'WZ KL', M+'UW',local=False)
    check('delayed',A+'akU dsU kyW ytZ srK sjL wzM wgN zhN',L+'WZ KL MN',M+'UW ZP')
    check('idle',A+'akU dsU kyW srK sjL wzM wgN zhN',L+'KL MN',M+'UW')
    check('marks',A+B+'acU cdV dsU afV', L+R+'UV',M+P)
    check('cross',A+B+'akU dlV dsU afV kyW lzX ynZ zoZ',L+R+'UV WZ XZ',M+P+'UW VX ZY')
