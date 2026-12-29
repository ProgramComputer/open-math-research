"""Reconstruction of the common-terminal cut, its path certificates, and all resulting covers.
Python 3.10+, standard library. Every graph comes from the triangle edges, with
no paths, cuts, triangle lists or packing numbers supplied.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations


def sides(t):
    return frozenset(''.join(sorted(e)) for e in combinations(t, 2))


def triangles(E):
    return {t for vertices in combinations(sorted(set(''.join(E))), 3)
            if sides(t := ''.join(vertices)) <= E}


def rank(tris):
    """DP by an edge e. A packing avoids e, or uses precisely one triangle on e."""
    @lru_cache(None)
    def visit(ts):
        if not ts:
            return 0
        inc = defaultdict(set)
        for t in sorted(ts):
            for e in sorted(sides(t)):
                inc[e].add(t)
        # Independent components before recursion
        start = {min(ts)}
        front = set(start)
        while front:
            new = set().union(*(inc[e] for t in front for e in sides(t))) - start
            start.update(new)
            front = new
        if len(start) != len(ts):
            return visit(frozenset(start)) + visit(ts - start)
        cand = max(inc.values(), key=len)
        return max(visit(ts - cand),
                   1 + max(visit(ts - set().union(*(inc[e] for e in sides(t)))) for t in cand))
    return visit(frozenset(tris))


def hit_all(ps):
    """Enumerate all smallest path transversals, without assuming ties or endpoints."""
    @lru_cache(None)
    def step(Q):
        if not Q:
            return {frozenset()}
        route = min(Q, key=lambda p: (len(p), p))
        allcuts = {sub | {v} for v in route
                   for sub in step(frozenset(p for p in Q if v not in p))}
        opt = min(map(len, allcuts))
        return {c for c in allcuts if len(c) == opt}
    return step(frozenset(ps))


def disjoint_families(ps, used=frozenset()):
    yield ()
    for i, p in enumerate(ps):
        if not used.intersection(p):
            for tail in disjoint_families(ps[i+1:], used.union(p)):
                yield (p, *tail)


def lift(opts, used=frozenset()):
    if not opts:
        return True
    return any(lift(opts[1:], used | sides(t)) for t in opts[0] if not sides(t) & used)


def norm(t):
    return ''.join(sorted(t))


def audit(name, owners, ordinary, matching, extra, A, *, live, require_both=False, require_relay=False):
    # Vertices are one-character names, capital tips and lower-case heads, x new.
    os = owners.split()
    H = set(''.join(o[:2] for o in os))
    A = set(A)
    assert A <= H and 'x' not in H
    M = {norm(e) for e in matching.split()}
    assert len(set(''.join(M))) == 2*len(M)
    native = set().union(*(sides(o) for o in os))
    assert len(native) == 3*len(os)
    E = native | M | {norm(e) for e in (ordinary + ' ' + extra).split()}
    star = {norm(h+'x') for h in H}
    ts = triangles(E)
    full = triangles(E | star)
    ranks = rank(ts), rank(triangles(E-M)), rank(triangles((E-M)|star))
    assert ranks == (len(os),)*3, (name, ranks)
    base = {norm(o[:2]):o[2] for o in os}
    byleg = {a+T:e for e,T in base.items() for a in e}
    contacts = sorted((t[2],t[:2]) for t in ts if t[0].isupper() and t[1].isupper())
    assert all(a in A for a,l in contacts if l not in M)
    alt = {e: sorted(t[0] for t in ts if t[1:]==e and t[0]!=T and t[0].isupper())
           for e,T in base.items()}
    mix = {e:next(iter(A & set(e))) for e in base if len(set(e)&A)==1}
    rr = {e for e in base if set(e) <= A}
    forbidden = {e for e,a in mix.items() if any(a+T not in byleg for T in alt[e])}
    chosen = set(live)
    assert all(byleg[w] in rr for w in chosen)
    neutral = {a+base[e] for e in rr for a in e}
    row = {e:a+base[e] for e,a in mix.items()}
    D = set(row.values()) | neutral
    def at(a,l):
        return {a+T for T in l}
    # Pure ordinary contacts are precisely those not sent to a shared terminal.
    pure = [(a,l) for a,l in contacts if l not in M and
            not at(a,l) & neutral]
    required = {s for a,l in pure for s in at(a,l)}
    good = {s for s in required if byleg[s] not in forbidden}
    assert good <= D
    for t in ts:
        if set(t) <= H:
            assert any(set(e).isdisjoint(A) or e in forbidden or
                       (e in rr and all(a+base[e] not in chosen for a in e))
                       for e in sides(t))
    private = {}
    for a,l in contacts:
        if l in M and a not in A:
            private[l] = a
    exposed = set(''.join(private))
    sink = {w for e,w in row.items() if e in forbidden or
            (w not in good and w[1] not in exposed)}
    # Check both safeguards for a suffix that starts after its last live leg.
    for w in chosen:
        a = w[0]
        for T in alt[byleg[w]]:
            assert a+T in byleg
            e = byleg[a+T]
            if e not in mix or a+T in good or T not in exposed:
                continue
            assert e not in forbidden
            b = e.replace(a,'')
            for V in alt[e]:
                assert a+V in byleg
                if V in exposed and byleg[a+V] in forbidden:
                    assert b+V in byleg and set(byleg[b+V]).isdisjoint(A)
    sources = good | {l for _,l in contacts}
    sinks = set(A) | sink | {'!'+l for l in private}
    sinks.update('#'+e for e in rr)
    arcs = defaultdict(set)
    # Paid requests and assigned contacts at each shared terminal while inactive.
    unpaid = defaultdict(list)
    for w in chosen:
        arcs[w].add('#'+byleg[w])
    for w in (set(row.values()) - sinks) | chosen:
        for V in alt[byleg[w]]:
            z = w[0] + V
            assert z in D, (name,w,z)
            if z in good:
                continue
            if z in neutral - chosen:
                dest = '#'+byleg[z]
                unpaid[dest].append({norm(z)})
            else:
                dest = z
            arcs[w].add(dest)
    exceptional = {}
    witness = {}
    for a,l in contacts:
        atlegs = at(a,l)
        if l in private:
            dst = '!'+l
            a = private[l]
        elif atlegs & neutral:
            dst = '#'+byleg[min(atlegs & neutral)]
            unpaid[dst].append(set(sides(a+l)))
        elif l not in M:
            if atlegs <= good:
                dst = a
            else:
                assert atlegs <= sink
                t,u = sorted(atlegs,key=lambda s: (s[1] in exposed, s),reverse=False)
                headtriangle = norm(set(byleg[t]+byleg[u]))
                assert headtriangle in ts
                dst = t
                exceptional[l,t] = u,headtriangle
        elif (atlegs & D) - good:
            dst = min((atlegs & D)-good)
        else:
            assert atlegs & good
            dst = a
        assert dst in sinks
        witness[l,dst] = norm(a+l)
        arcs[l].add(dst)
    fee = {d:min(set.intersection(*arms)) for d,arms in unpaid.items()}
    assert not (sinks & sources)
    def paths(p):
        v = p[-1]
        if v in sinks:
            yield p
        else:
            for nxt in arcs[v]:
                if nxt not in p:
                    yield from paths((*p,nxt))
    ps = sorted(p for s in sources for p in paths((s,)))
    def lifts(family):
        opts = []
        omit = set()
        reserved = set()
        for p in family:
            end = p[-1]
            if end in A or end.startswith('!'):
                opts.append([witness[p]])
            elif end.startswith('#'):
                opts.append([norm(end[1:]+base[end[1:]])])
            elif end[1] not in exposed:
                opts.append([norm(byleg[end]+end[1])])
            elif p in exceptional:
                u,ht = exceptional[p]
                opts.append([ht])
                if any(q[-1]==u for q in family):
                    omit.add(u)
                    opts.append([witness[p]])
            else:
                reserved.add(p)
        for p in reserved:
            if p[-1] in omit:
                continue
            # Only positions after the last shared vertex and its first mixed successor.
            start = 1 + max((i+1 for i,w in enumerate(p) if w in chosen), default=0)
            real = set()
            for i in range(start,len(p)):
                w = p[i]
                real.update(norm(byleg[v]+w[1]) for v in p[i-1:i+1])
            assert real and real <= ts, (name,p)
            opts.append(sorted(real))
        assert len(opts)==len(family) and lift(sorted(opts,key=len)), (name,family,opts)
    count = maximum = 0
    relay = False
    for family in disjoint_families(ps):
        lifts(family)
        for p in family:
            if p[-1].startswith('#'):
                e = p[-1][1:]
                if any(q[-1] in sink and q[-1][1] in exposed and
                       any(a+base[e] in q for a in e) for q in family if q!=p):
                    relay = True
        count += 1
        maximum = max(maximum, len(family))
    cuts = hit_all(ps)
    assert maximum <= len(os)
    assert relay or not require_relay
    for C in cuts:
        assert len(C) == maximum
        visited = set(sources - C)
        while True:
            nxt = set().union(*(arcs[v] for v in visited)) - C - visited
            if not nxt:
                break
            visited.update(nxt)
        assert not sinks & visited
        S = good | visited
        pay = set()
        active = {byleg[w] for w in chosen & visited if w[0] in C}
        if require_both:
            assert any(all(a+base[e] in visited and a in C for a in e) for e in active)
        for e,T in base.items():
            if e in active:
                assert '#'+e in C
                pay.update(norm(a+T) for a in e)
            elif e in row and row[e] in S and row[e][0] in C:
                pay.add(norm(row[e]))
            else:
                pay.add(e)
        for w in C:
            if w.startswith('#'):
                if w[1:] not in active and w in fee:
                    pay.add(fee[w])
            elif w.startswith('!'):
                pay.add(w[1:])
            elif w in A:
                pay.add(norm(w+'x'))
            elif w.isupper():
                pay.add(w)
            elif w in S:
                pay.add(byleg[w])
            else:
                pay.add(norm(w))
        assert pay <= E | star and len(pay) <= len(os)+len(C)
        assert all(pay & sides(t) for t in full), (name,C,pay,[t for t in full if not pay & sides(t)])
    print(name, len(full), ranks, len(ps), count, maximum, len(cuts))
    return maximum
