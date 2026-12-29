"""Independent check for the common-terminal transfer.

Only Python's standard library is used. No code, computed graph or certificate
is imported from the producer. An owner is a three-letter name such as abR.
"""
from collections import defaultdict
from itertools import combinations, product


def canon(s):
    return "".join(sorted(s))


def edges(s):
    return frozenset(map(canon, combinations(s, 2)))


def triangles(E):
    V = sorted(set("".join(E)))
    return {canon(t) for t in combinations(V, 3) if edges(t) <= E}


def check_rank(E, q):
    # The given owners provide the lower bound. For the upper bound, color
    # the graph joining edge-disjoint triangles, then branch on a largest clique.
    nodes = sorted(triangles(E))
    links = [sum(1 << j for j,u in enumerate(nodes) if not edges(t) & edges(u))
             for t in nodes]
    def feasible(bits, need):
        if not need:
            return True
        order = []
        color = 0
        left = bits
        while left:
            color += 1
            pool = left
            while pool:
                bit = pool & -pool
                i = bit.bit_length() - 1
                left ^= bit
                pool &= ~(bit | links[i])
                order.append((bit, i, color))
        for bit, i, bound in reversed(order):
            if bound < need:
                return False
            if feasible(bits & links[i], need - 1):
                return True
            bits ^= bit
        return False
    assert not feasible((1 << len(nodes)) - 1, q + 1)


def pack(T, used, E):
    assert edges(T) <= E and not (edges(T) & used), (T, used)
    used.update(edges(T))


def check(name, owners, rows, ordinary, matching, extra, live):
    owners = owners.split()
    O = {canon(o[:2]):o[-1] for o in owners}
    q = len(owners)
    assert q == len(O)
    legs = {h+t:e for e,t in O.items() for h in e}
    assert len(legs) == 2*q
    H = set("".join(O))
    A = set(rows)
    assert A <= H and "x" not in H
    J = {e for e in O if set(e) <= A}
    K = {e for e in O if set(e).isdisjoint(A)}
    X = set(O) - J - K
    r = {e:next(iter(set(e) & A)) for e in X}
    col = {e:e.replace(r[e], "") for e in X}
    M = set(map(canon, matching.split()))
    assert len(set("".join(M))) == 2*len(M) and all(e.isupper() for e in M)
    E = set().union(*(edges(t) for t in owners)) | M | set(map(canon, (ordinary+" "+extra).split()))
    star = {canon("x"+a) for a in H}
    for G in E, E-M, (E-M)|star:
        assert all(edges(o) <= G for o in owners)
        check_rank(G, q)
    ts = triangles(E)
    full = triangles(E|star)
    assert not any(t.isupper() for t in ts)
    alt = {e:{t[0] for t in ts if t[1:] == e and t[0].isupper() and t[0] != O[e]}
           for e in O}
    contacts = {t for t in ts if t[:2].isupper()}
    own = {t:{legs[t[2]+T] for T in t[:2] if t[2]+T in legs} for t in contacts}
    assert all(own[t] and (t[:2] in M or (t[2] in A and len(own[t]) == 2)) for t in contacts)
    private = {t[:2]:t[2] for t in sorted(contacts) if t[2] not in A}
    assert set(private) <= M
    block = {T:a for L,a in private.items() for T in L}
    pure = {t for t in contacts if t[:2] not in M and own[t] <= X}
    required = set().union(*(own[t] for t in pure))
    forbidden = {e for e in X if any(r[e]+T not in legs for T in alt[e])}
    good = required - forbidden
    terminals = forbidden | {e for e in X-good if O[e] not in block}
    live = set(live.split())
    assert all(legs[w] in J for w in live)
    fixed = K | forbidden | (J - {legs[w] for w in live})
    assert all(edges(t) & fixed for t in ts if t.islower())
    # Verify the consequences of both short exchanges from the incidence lists.
    aux = set()
    for t in pure:
        if own[t] & forbidden:
            assert own[t] <= forbidden
            assert [v for v in pure if own[t]&own[v]] == [t]
            e = canon(col[b] for b in own[t])
            assert e in K - aux and t[2]+O[e] not in legs
            aux.add(e)
        else:
            assert own[t] <= good
    for e in good:
        for T in alt[e]:
            if legs[r[e]+T] in forbidden:
                assert legs.get(col[e]+T) in K

    # The domain of a charged cut vertex is encoded as follows. Mixed vertices
    # use their base, live legs use row-tip names, rows have one letter, labels
    # are uppercase, * marks a private sink and # the common sink.
    sources = good | {t[:2] for t in contacts}
    sinks = A | terminals | {"*"+l for l in private} | {"#"+e for e in J}
    N = defaultdict(set)
    pay_if_inactive = defaultdict(list)
    for w in live:
        N[w].add("#"+legs[w])
    for w in (X-terminals) | live:
        e, a = (w,r[w]) if w in X else (legs[w], w[0])
        for T in alt[e]:
            u = a+T
            assert u in legs
            f = legs[u]
            if f in good:
                continue
            if f in X:
                N[w].add(f)
            elif u in live:
                N[w].add(u)
            else:
                assert f in J
                N[w].add("#"+f)
                pay_if_inactive[f].append({canon(u)})
    witness = {}
    exceptional = {}
    for t in sorted(contacts):
        l,a = t[:2],t[2]
        if l in private:
            t = l+private[l]
            v = "*"+l
        elif own[t] & J:
            e = min(own[t] & J)
            v = "#"+e
            pay_if_inactive[e].append(edges(t))
        elif t in pure and own[t] <= forbidden:
            v,mate = sorted(own[t], key=lambda e:(O[e] in block,O[e]))
            exceptional[l,v] = mate
        elif own[t] - good:
            assert l in M
            v = min(own[t] - good)
        else:
            v = a
        assert v in sinks
        N[l].add(v)
        witness[l,v] = t
    fee = {e:min(set.intersection(*map(set,L))) for e,L in pay_if_inactive.items()}
    incoming = set().union(*(N[w] for w in live))
    direct = incoming & forbidden & {e for e in X if O[e] in block}
    short = {(e,f) for e in incoming & (X-good-terminals) for f in N[e]&forbidden
             if O[f] in block and legs.get(col[e]+O[f]) not in K}
    # Test 2 prohibits both types of unprotected continuation.
    assert not direct and not short

    def routes(p):
        if p[-1] in sinks:
            yield p
        else:
            for v in N[p[-1]] - set(p):
                yield from routes(p+(v,))
    paths = sorted(p for s in sources for p in routes((s,)))
    def families(i, chosen, used):
        yield chosen
        for j in range(i,len(paths)):
            p = paths[j]
            if not used.intersection(p):
                yield from families(j+1, chosen+(p,), used.union(p))

    def realize(P):
        taken = set()
        omit = set()
        todo = []
        ends = {p[-1] for p in P}
        for p in P:
            z = p[-1]
            if z in A or z.startswith("*"):
                pack(witness[p], taken, E)
            elif z.startswith("#"):
                pack(z[1:]+O[z[1:]], taken, E)
            elif O[z] not in block:
                pack(z+O[z], taken, E)
            elif p in exceptional:
                mate = exceptional[p]
                assert O[mate] in block
                pack(set(z+mate), taken, E)
                if mate in ends:
                    pack(witness[p], taken, E)
                    omit.add(mate)
            else:
                todo.append(p)
        todo = [p for p in todo if p[-1] not in omit]
        assert len(taken) == 3*(len(P)-len(todo))
        alloptions = []
        for p in todo:
            sliced = p[1+max((i for i,w in enumerate(p) if w in live),default=-1):]
            assert len(sliced) >= 2 and set(sliced) <= X
            opts = {}
            for i in range(1,len(sliced)):
                f = sliced[i]
                T = O[f]
                assert T in block and f not in good
                for y in sliced[i-1:i+1]:
                    h = canon(col[y]+T)
                    tr = y+T
                    assert edges(tr) <= E and taken & edges(tr) <= {h}
                    if h not in taken:
                        opts[h] = tr
            alloptions.append(opts)
        # Inspect Hall's inequalities, then realize the triangles using only
        # the matched column labels. Independently check all three edge types.
        for k in range(1,len(alloptions)+1):
            for sub in combinations(alloptions,k):
                if len(set().union(*sub)) < k:
                    return False
        for choices in product(*alloptions):
            if len(set(choices)) == len(choices):
                for h,opts in zip(choices,alloptions):
                    pack(opts[h], taken, E)
                assert len(taken) == 3*len(P)
                return True
        raise AssertionError("no SDR after Hall passed")

    total = failed = 0
    by_size = defaultdict(lambda:[0,0])
    best = ()
    for P in families(0, (), frozenset()):
        total += 1
        bad_family = not realize(P)
        failed += bad_family
        by_size[len(P)][bad_family] += 1
        if len(P) > len(best):
            best = P
    assert not failed
    # Enumerate all minimum cuts by choosing one vertex on each member of a
    # largest packing of paths. A cut attaining this lower bound is required.
    cuts = 0
    for transversal in product(*best):
        C = set(transversal)
        if not all(C.intersection(p) for p in paths):
            continue
        cuts += 1
        reachable = sources-C
        todo = list(reachable)
        while todo:
            w = todo.pop()
            for v in N[w] - C - reachable:
                todo.append(v)
                reachable.add(v)
        assert not reachable & sinks
        S = good | (X & reachable)
        active = {legs[w] for w in live & reachable if w[0] in C}
        bought = set()
        for e,T in O.items():
            if e in active:
                assert "#"+e in C
                bought.update(canon(a+T) for a in e)
            elif e in S and r[e] in C:
                bought.add(canon(r[e]+T))
            else:
                bought.add(e)
        for v in C:
            if v in A:
                bought.add(canon("x"+v))
            elif v in live:
                bought.add(canon(v))
            elif v in X:
                bought.add(v if v in S else canon(r[v]+O[v]))
            elif v.startswith("#"):
                e = v[1:]
                if e in fee and e not in active:
                    bought.add(fee[e])
            else:
                bought.add(v.removeprefix("*"))
        assert bought <= E|star and len(bought) <= q+len(C) <= 2*q
        assert all(edges(t)&bought for t in full)
    assert cuts
    print(name, len(full), q, len(paths), total, len(best), cuts, len(direct), len(short), failed, by_size[len(best)])


def main():
    print("case triangles rank paths families cut cuts direct short failures maximum[pass,fail]")
    root = "abR ahS cdR ckS acT"
    check("opposite", root+" apU aqV cmL cnP","ac","RS UV LP","","bT dT","aT cT")
    check("unexposed", root+" aeW cfW","ac","RS","","bT dT","aT cT")
    check("ordinary", root+" aeW cfW","ac","RS WT","","","aT cT")
    check("matching", root,"ac","RS","TJ","cJ aJ","")
    for i,L in enumerate(("aT cT","aT","cT")):
        check("relay"+str(i), root+" aeW cmW agD afQ eyD fyV glQ","ac","RS","WJ DL QN",
              "bT dT aV gQ eJ gL fN",L)
    check("exceptional","abR ahS bhV apP aqQ pqS dcR deS","ad","RS PQ","RU ST","aV cU hT","")


if __name__ == "__main__":
    assert __debug__
    main()
