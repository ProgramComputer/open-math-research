"""Independent finite checks for peeling.md and parity-obstruction.md.

Run with Python 3.9+ and assertions enabled. No third-party dependencies.
"""
from collections import Counter
from itertools import chain, combinations, product


def bipartite(pairs):
    """Merge signed component labels, enforcing opposite signs on each edge."""
    group = {}
    for u, v in pairs:
        if u not in group:
            group[u] = 1 + max(map(abs, group.values()), default=0)
        if v not in group:
            group[v] = -group[u]
        a, b = group[u], group[v]
        if a == b:
            return False
        if a != -b:
            for w, c in group.items():
                if abs(c) == abs(b):
                    group[w] = -a * (c // b)
    return True


def endpoint_surpluses(link):
    """Enumerate vertex subsets and matchings independently of the checker."""
    vertices = set(chain.from_iterable(link))
    # A bit per link edge. Collapse vertex subsets hitting the same edges
    # to the smallest size of a subset hitting exactly those edges.
    inc = {v: sum(1 << i for i, e in enumerate(link) if v in e)
           for v in vertices}
    costs = {0: 0}
    for v in vertices:
        for hit, k in list(costs.items()):
            union = hit | inc[v]
            costs[union] = min(costs.get(union, k + 1), k + 1)
    by_cost = sorted((k, hit) for hit, k in costs.items())
    surplus = Counter()

    def visit(free, size, met, taken):
        if not free:
            if size:
                required = met & ~taken
                cost = next(k for k, hit in by_cost if hit & required == required)
                assert cost > size
                surplus[cost - size] += 1
            return
        u = min(free)
        visit(free - {u}, size, met, taken)
        for v in free - {u}:
            edge = inc[u] & inc[v]
            if edge:
                visit(free - {u, v}, size + 1, met | inc[u] | inc[v], taken | edge)

    visit(vertices, 0, 0, 0)
    return sum(surplus.values()), surplus[1]


def check_separation(m, r, expected):
    W = list(range(2*m))
    A = list(range(2*m, 2*m + r))
    B = list(range(2*m + r, 2*m + 2*r))
    V = set(W + A + B)
    pairs = list(zip(W[::2], W[1::2]))
    # Recover the graph from the predicted faces, then check all triples.
    faces = list(map(frozenset, chain(
        product(W, A, B), ((u, v, j) for u, v in pairs for j in A + B))))
    edges = {e for t in faces for e in combinations(sorted(t), 2)}
    assert len(faces) == len(set(faces)) == 2*m*r*(r + 1)
    assert len(edges) == m + 4*m*r + r*r
    assert (set(faces) ==
            {frozenset(t) for t in combinations(sorted(V), 3)
             if set(combinations(t, 2)) <= edges})

    seen = set(faces[:1])
    while True:
        reached = {e for t in seen for e in combinations(sorted(t), 2)}
        old = len(seen)
        seen.update(t for t in faces if any(e in reached for e in combinations(sorted(t), 2)))
        if old == len(seen):
            break
    assert len(seen) == len(faces)

    # Every group would be a subset of the vertices with bipartite links.
    for omit in list(V) + [None]:
        remaining = [t for t in faces if omit not in t]
        possible = [x for x in V - {omit}
                    if bipartite(t - {x} for t in remaining if x in t)]
        assert len(possible) == int(omit in W)
        for j in range(1, 1 + len(possible)):
            for group in combinations(possible, j):
                assert any(len(t.intersection(group)) == 1 for t in remaining)

    stats = [endpoint_surpluses([t - {x} for t in faces if x in t])
             for x in (W[0], B[0])]
    # Each reduced link edge comes from a face meeting exactly one center.
    remaining = faces[:]
    for x, z in pairs + sorted(edges - set(pairs)):
        assert bipartite(t - {x, z} for t in remaining if len(t & {x, z}) == 1)
        remaining = [t for t in remaining if not {x, z} <= t]
    assert not remaining
    result = len(faces), len(edges), stats[0], stats[1]
    assert result == expected, result
    print(f"m={m} r={r} triangles, edges, (matchings, unit surpluses) per link: {result}")


def check_obstruction_graph():
    """Build the m=7 graph and check the two explicit packing/cover pairs."""
    m = 7
    b = 2 * (m*m - 4)
    x, z = 0, 1
    common = {2, 3, 4, 5}
    L = [[2, 3] + list(range(6, 11)), [4, 5] + list(range(11, 16))]
    H = [[2, 4] + list(range(16, 21)), [3, 5] + list(range(21, 26))]
    X, Z = set(L[0] + L[1]), set(H[0] + H[1])
    vertices = set(range(26 + b))
    added = vertices - set(range(26))

    def edge(i, j):
        return tuple(sorted((i, j)))

    def triangle(triple):
        return frozenset(combinations(sorted(triple), 2))

    bases = {edge(u, v) for s, d in (L, H) for u, v in product(s, d)
             if u not in common or v not in common}
    edges = bases | {edge(i, j) for i, j in product(X | Z, added)}
    edges |= {edge(x, i) for i in X} | {edge(z, i) for i in Z} | {edge(x, z)}
    faces = {triangle(q) for q in combinations(sorted(vertices), 3)
             if triangle(q) <= edges}
    assert len(bases) == b and len(faces) == b*b + b + 4
    for center, other, side in ((x, z, X), (z, x, Z)):
        neighbors = {u for u in vertices if edge(center, u) in edges} - {other}
        assert neighbors == side
        assert {e for e in edges if set(e) <= side} == {e for e in bases if set(e) <= side}

    def lost(packing):
        used = set().union(*packing)
        assert set(packing) <= faces and len(used) == 3 * len(packing)
        return [f for f in faces if f & used]

    full = [triangle((i, j, w)) for (i, j), w in zip(sorted(bases), sorted(added))]
    full.append(triangle((x, z, 2)))
    assert len(full) == b + 1 and len(lost(full)) == len(faces)
    assert all(f & (bases | {edge(x, z)}) for f in faces)

    local = []
    payments = {edge(x, z)}
    for u, (s, d) in ((x, L), (z, H)):
        for i, j in zip(s, reversed(d)):
            local.append(triangle((u, i, j)))
            payments.update([edge(i, j), edge(u, i)])
    affected = lost(local)
    assert all(f & payments for f in affected)
    assert len(payments) == 2 * len(local) + 1
    result = (len(vertices), len(edges), len(faces), len(full),
              len(local), len(payments), len(affected))
    assert result == (116, 2279, 8194, 91, 14, 29, 1354), result
    print("m=7 vertices, edges, triangles, global optimum, local packing, payments, lost:", result)


def check_obstruction_matchings():
    """Enumerate all matchings in the reduced link for m=7 and test Lemma 2."""
    m = 7
    side = (1 << m) - 1
    # In a 14-bit mask the low bits represent the left side. The first two
    # vertices on each side belong to T. Each row lists right neighbors.
    common = 3 | (3 << m)
    adj = [side ^ 3]*2 + [side]*(m - 2)
    weights = [bin(q).count("1") for q in range(side + 1)]
    counts, equality = Counter(), Counter()
    # Index -1 means no triangle on the center edge.
    choices = {t: set() for t in (-1, 0, 1, m, m + 1)}

    def check_cover(t, size, ends, rows):
        extra = int(t >= 0)
        D = ends | ((1 << t) if extra else 0)
        left, right = D & side, D >> m
        required = [rows[u] if (left >> u) & 1 else rows[u] & right for u in range(m)]
        counts[extra] += 1
        forced = [0] * (side + 1)
        for omit in range(side + 1):
            # For each omitted subset of the left side, take exactly the
            # right vertices adjacent to it along the required edges.
            if omit:
                bit = omit & -omit
                forced[omit] = forced[omit ^ bit] | required[bit.bit_length() - 1]
            cost = m - weights[omit] + weights[forced[omit]]
            assert cost >= size + extra
            if cost == size + extra:
                cover = (side ^ omit) | (forced[omit] << m)
                assert ((size == 0 and cover == D) or
                        (size == m - extra and cover in (side, side << m)))
                equality[extra, size] += 1
                choices[t].add((size, ends & common, cover & common))

    def visit(i, size, ends, rows):
        if i == m:
            check_cover(-1, size, ends, rows)
            for t in (0, 1, m, m + 1):
                if not ends & (1 << t):
                    check_cover(t, size, ends, rows)
            return
        visit(i + 1, size, ends, rows + [adj[i]])
        free = adj[i] & ~(ends >> m)
        while free:
            bit = free & -free
            free ^= bit
            visit(i + 1, size + 1, ends | (1 << i) | (bit << m), rows + [adj[i] ^ bit])

    visit(0, 0, 0, [])

    def transpose(mask):
        # Swap t_01 and t_10 to align the common vertices in the two links.
        return ((mask & (1 | (1 << (m + 1)))) |
                ((mask & 2) << (m - 1)) | ((mask & (1 << m)) >> (m - 1)))

    tested = 0
    for t, other in [(-1, -1), (0, 0), (1, m), (m, 1), (m + 1, m + 1)]:
        for (r, ends, paid), (s, ends2, paid2) in product(choices[t], choices[other]):
            if r + s + int(t >= 0) == 0:
                continue
            lost = common if t >= 0 else ends | transpose(ends2)
            assert lost & ~(paid | transpose(paid2))
            tested += 1
    assert counts == {0: 80706, 1: 118124}
    assert equality == {(0, 0): 1, (0, 7): 4800, (1, 0): 4, (1, 6): 28800}
    assert len(choices[-1]) == 3 and all(len(choices[t]) == 7 for t in choices if t >= 0)
    assert tested == 204
    print("m=7 cases by a:", dict(counts), "equality by (a,r):", dict(sorted(equality.items())))
    print("Nonempty paired choices leaving a lost triangle unpaid:", tested)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_separation(2, 3, (48, 35, (111, 57), (99, 51)))
    check_separation(3, 4, (120, 67, (792, 240), (1735, 136)))
    check_separation(3, 5, (180, 88, (6555, 1355), (5647, 1113)))
    check_obstruction_graph()
    check_obstruction_matchings()
