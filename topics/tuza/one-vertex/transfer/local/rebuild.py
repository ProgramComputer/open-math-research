"""Reconstruct overlap.py from the four cycles. Python 3.10+, assertions on.

Edges and triangles are sorted tuples. The rank uses branch-and-reduce on
the conflict graph of triangles. No code is imported from the proposal.
"""
from functools import lru_cache
from itertools import combinations, product

assert __debug__


def edge(*v):
    return tuple(sorted(v))


def triples(G):
    neigh = {}
    for i, j in G:
        neigh.setdefault(i, set()).add(j)
        neigh.setdefault(j, set()).add(i)
    return {(i, j, k) for i, j in G for k in neigh[i] & neigh[j] if j < k}


def sides(T):
    return set(combinations(T, 2))


def packable(W, G):
    return all(sides(t) <= G for t in W) and len(set().union(*map(sides, W))) == 3*len(W)


def rank(G):
    Ts = sorted(triples(G))
    neighbours = [sum(1 << j for j, s in enumerate(Ts)
                      if i != j and sides(t) & sides(s)) for i, t in enumerate(Ts)]

    def vertices(mask):
        while mask:
            b = mask & -mask
            yield b.bit_length()-1
            mask ^= b

    @lru_cache(None)
    def mis(mask):
        if not mask:
            return 0
        # A maximum independent set can take a degree-zero or degree-one vertex.
        v, d = -1, -1
        for i in vertices(mask):
            n = (neighbours[i] & mask).bit_count()
            if n <= 1:
                return 1 + mis(mask & ~((1 << i) | neighbours[i]))
            if n > d:
                v, d = i, n
        comp = todo = 1 << v
        while todo:
            i = (todo & -todo).bit_length()-1
            todo ^= 1 << i
            extra = mask & neighbours[i] & ~comp
            todo |= extra
            comp |= extra
        if comp != mask:
            return mis(comp) + mis(mask ^ comp)
        rest = mask ^ (1 << v)
        return max(mis(rest), 1 + mis(rest & ~neighbours[v]))

    return mis((1 << len(Ts))-1)


def overlap():
    # Two pairs of cycles. Positions 0..4 within each pair share a column.
    rows = 'abde'
    cols = ('stuvw', 'fghij')
    tips = [tuple(chr(65+5*i+j) for j in range(5)) for i in range(4)]
    N = {edge(r, c, t) for i, r in enumerate(rows) for c, t in zip(cols[i//2], tips[i])}
    roots = N.copy()
    extra = [('a', 'k', 'U'), ('d', 'l', 'V'), ('d', 's', 'U'),
             ('a', 'f', 'V'), ('k', 'y', 'W'), ('l', 'z', 'X')]
    N |= {edge(*s) for s in extra}
    M = {edge(u, v) for i in (0, 2) for u, v in zip(tips[i], tips[i+1])}
    M |= {edge('U', 'W'), edge('V', 'X')}
    labels = {edge(C[j], C[(j+1)%5]) for C in tips for j in range(5)}
    native_edges = set().union(*map(sides, N))
    F = native_edges | M | labels | {edge('U', 'V')}
    H = {v for e in F for v in e if v.islower()}
    R = set(rows)
    X = {edge(h, 'x') for h in H}
    bases = {e for e in F if set(e) <= H}
    assert not triples(bases) and len(bases) == len(N) == 26
    assert all(len(H.intersection(t)) == 2 for t in N)
    assert len({v for e in M for v in e}) == 2*len(M) and all(H.isdisjoint(m) for m in M)
    T = triples(F)
    W = {t for t in T if any(m in sides(t) for m in M)}
    O = {t for t in T-W if len(set(t) & H) == 1}
    assert len(W) == len(M) and all(not R.intersection(t) for t in W)
    assert all(sum(m in sides(t) for t in W) == 1 for m in M)
    assert O == {edge(r, C[j], C[(j+1)%5]) for C,r in zip(tips, rows)
                 for j in range(5)} | {edge(*'aUV'), edge(*'dUV')}
    assert T-O-W-N == {edge(*'asU'), edge(*'dfV')}
    graphs = (F, F-M, (F-M) | X)
    assert all(packable(N, G) for G in graphs)
    ranks = tuple(rank(G) for G in graphs)
    print('overlap', len(H), 'heads,', len(T), 'old triangles,', len(O),
          'ordinary contacts, ranks', *ranks)
    assert ranks == (26,26,26)

    blocked = {n for n in N if any(sides(n) & sides(t) for t in W)}
    B = {n for n in blocked if R.intersection(n)}
    assert B - roots == {edge(*'akU'), edge(*'dlV')}
    assert N-blocked == {edge(*'afV'), edge(*'dsU')}
    assert len(blocked) - len(W) == 12

    def leg(t):
        return edge(*(v for v in t if v in R or v.isupper()))

    def base(t):
        return edge(*(H.intersection(t)))

    def missed(cover):
        assert cover <= F|X
        return {t for t in triples(F|X) if sides(t).isdisjoint(cover)}

    rows_legs = [{edge(r,v) for v in C} for r,C in zip(rows,tips)]
    cycle_covers = [[set(c) for c in combinations(l,3)
                     if all(t in {edge(*'aUV'),edge(*'dUV')} or
                            leg0 not in sides(t) or set(c)&sides(t)
                            for leg0 in l for t in O)] for l in rows_legs]
    assert [len(v) for v in cycle_covers] == [5]*4
    all_covers = [set().union(*c) for c in product(*cycle_covers)]
    assert all(missed(bases|M|v) == {edge(*'aUV'),edge(*'dUV')} for v in all_covers)
    print(len(all_covers), 'minimum cycle covers all miss exactly aUV and dUV without the displaced payments')
    for chosen in ['aUV', 'dUV']:
        supports = {t for t in O if not {'U','V'} <= set(t)} | {edge(*chosen)}
        S = {n for n in B if any(leg(n) in sides(t) for t in supports)}
        assert len(S) == 21 and roots <= S
        arcs = [(l,r,t) for l in S for r in B-S for t in T-O-W-N
                if base(l) in sides(t) and leg(r) in sides(t)]
        (src, dst, new), = arcs
        (disp,) = [n for n in N-blocked if sides(n)&sides(new)]
        revised = (B-{dst})|{disp}
        live = {leg(n) for n in revised}
        Oprime = {t for t in O if len(live & sides(t)) == 2}
        assert len(live) == len(revised) and len(Oprime) == 21 and edge(*chosen) in Oprime
        match = {edge(r,C[j],C[j+1]) for r,C in zip(rows,tips) for j in (0,2)}
        match.add(edge(*chosen))
        Q = (N - blocked - {disp}) | W | match | {new}
        assert len(Q) == 23 and packable(Q,F)
        for left in [False,True]:
            removed = S-({src} if left else set())
            spoke = (bases - {base(t) for t in removed}) | M | {leg(t) for t in S}
            spoke |= {edge(r,'x') for r in R} | {leg(t) for t in N-blocked}
            if not left:
                spoke.add(leg(dst))
            assert not missed(spoke) and len(spoke) == 45
        initial = bases | M | {leg(t) for t in N-blocked-{disp}}
        ends = sides(edge(*chosen)) & live
        assert len(ends) == 2
        for v, endpoint in product(all_covers, ends):
            second = initial | v | {endpoint}
            assert not missed(second) and len(second) == 52
        print(chosen, 'supports', len(S), 'transition', ''.join(new), 'displaces', ''.join(disp),
              'packing', len(Q), 'spoke covers 2 x 45, base covers', len(ends)*len(all_covers), 'x 52')


if __name__ == '__main__':
    overlap()
