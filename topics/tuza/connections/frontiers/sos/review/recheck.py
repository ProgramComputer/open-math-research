"""Independent, exact tests of the finite graph and moment constructions."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product


def edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def triangle(a, b, c):
    return tuple(sorted((a, b, c)))


def sides(T):
    return combinations(T, 2)


def projected_residues():
    """Classify all directed closed walks of length three in the 16-label lift."""
    n = 8191
    offsets = (0, 1, 4944, 3289, 221, 7326, 5564, 6123,
               203, 771, 2399, 1381, 6825, 7762, 6439, 500)
    L = range(len(offsets))
    rows = range(3)
    pairs = {edge(d, d ^ w) for d in L for w in (1, 2, 4, 8, 15)}
    assert len(pairs) == 40
    masks = [(1 << a) | (1 << b) for a, b in pairs]
    sizes = Counter(x.bit_count() for x in range(1 << 16) if all(m & x != m for m in masks))
    assert max(sizes) == 5
    paths = {(s, r):{} for s, r in product(rows, repeat=2)}

    def put(s, r, value, labels):
        d = value % n
        assert d not in paths[s, r] and (s != r or d != 0)
        paths[s, r][d] = labels

    for s, scale in enumerate((1, 2, -3)):
        r = (s + 1) % 3
        for b in L:
            put(s, r, scale * offsets[b], (b,))
            put(r, s, -scale * offsets[b], (b,))
        for b, c in pairs:
            step = scale * (offsets[c] - offsets[b])
            put(r, r, step, (b, c))
            put(r, r, -step, (c, b))
    cycles = Counter()
    for s, r, u in product(rows, repeat=3):
        for a, i in paths[s, r].items():
            for b, j in paths[r, u].items():
                k = paths[u, s].get((-a - b) % n)
                if k is None:
                    continue
                sides = [(s, r, i), (r, u, j), (u, s, k)]
                if len({s, r, u}) == 3:
                    assert i == j == k
                    cycles["block"] += 1
                else:
                    # Rotate to start with the same-type step. This also
                    # checks that a three-step walk in one type is impossible.
                    ix, = [h for h in rows if sides[h][0] == sides[h][1]]
                    ((x, _, (d, e)), (_, z, (f,)), (_, _, (g,))) = sides[ix:] + sides[:ix]
                    assert (z + 1) % 3 == x and (d, e) == (g, f)
                    cycles["link"] += 1
    assert cycles == {"block":6 * len(L), "link":6 * 3 * len(pairs)}
    print(f"Cyclic lift N={n} alpha={max(sizes)} maximum_sets={sizes[5]} "
          f"closed_block_walks={cycles['block']} closed_link_walks={cycles['link']}")


def small_graph(n, offsets, t):
    """Use all vertices of a cyclic incidence lift with cycle labels."""
    q = len(offsets)
    L = range(q)
    I = range(t)
    points = range(3 * n)
    clones = range(3 * n * t**2)
    outgoing = {v: {} for v in points}
    blocks = {}
    for d, x in product(L, range(n)):
        B = d * n + x
        rows = tuple(n * s + (x + w * offsets[d]) % n for s, w in enumerate((0, 1, 3)))
        blocks[B] = set(rows)
        for v, w in zip(rows, rows[1:] + rows[:1]):
            assert d not in outgoing[v]
            outgoing[v][d] = (B, w)
    assert all(set(row) == set(L) and len({w for _, w in row.values()}) == q
               for row in outgoing.values())

    def clone(v, i, j):
        return t**2 * v + t * i + j

    # Edge categories encode a point v and either one label or two labels.
    graph = [set() for _ in clones]
    tags = {}

    def register(a, b, tag):
        assert edge(a, b) not in tags
        tags[edge(a, b)] = tag
        graph[a].add(b)
        graph[b].add(a)

    for v, d in product(points, L):
        e = (d + 1) % q
        y = outgoing[v][d][1]
        z = outgoing[v][e][1]
        for i, j, k in product(I, repeat=3):
            register(clone(v, i, j), clone(y, j, k), (v, d))
            register(clone(y, i, j), clone(z, i, k), (v, d, e))
    assert all(len(N) == 4 * t * q for N in graph)

    # Discover the triangles without using their predicted shapes.
    triangles = set()
    for (a, b), tag in tags.items():
        common = graph[a] & graph[b]
        assert len(common) == (1 + 2 * t if len(tag) == 2 else t)
        assert all(common.isdisjoint(graph[c]) for c in common)  # K4-free
        triangles.update((a, b, c) for c in common if c > b)
    old = {}
    links = set()
    faces = {e: [] for e in tags}
    for T in triangles:
        labels = [tags[e] for e in sides(T)]
        for e in sides(T):
            faces[e].append(T)
        assert any(len(tag) == 2 and tag[1] not in ({1, 3} if tag[0] // n == 1 else {0, 2})
                   for tag in labels)  # upper bound for the integral cover
        new = [tag for tag in labels if len(tag) == 3]
        if not new:
            B, = {outgoing[v][d][0] for v, d in labels}
            assert {v for v, _ in labels} == blocks[B]
            old[T] = B
        else:
            (v, d, e), = new
            assert {tag for tag in labels if len(tag) == 2} == {(v, d), (v, e)}
            links.add(T)
    M = n * q * t**3
    assert len(old) == M and len(links) == 3 * n * q * t**4
    for e, tag in tags.items():
        assert sum(T in old for T in faces[e]) == (len(tag) == 2)
    stack = [next(iter(triangles))]
    seen = set(stack)
    while stack:
        for e in sides(stack.pop()):
            for T in faces[e]:
                if T not in seen:
                    seen.add(T)
                    stack.append(T)
    assert seen == triangles

    # Check the projected charging certificate on all connected supports of
    # size at most three. For each uncharged block, brute-force one point per
    # other block. Every possible link must use one of those point/block pairs.
    adj = {B: set() for B in blocks}
    shared = {}
    for v in points:
        for (a, _), (b, _) in combinations(outgoing[v].values(), 2):
            assert edge(a, b) not in shared
            shared[edge(a, b)] = v
            adj[a].add(b)
            adj[b].add(a)
    U = {frozenset({a}) for a in blocks}
    checked = 0
    for size in range(1, 4):
        for S in U:
            assert len(set.union(*(blocks[a] for a in S))) == 2 * size + 1
            demands = [(a, b, shared[edge(a, b)]) for a, b in combinations(S, 2)
                       if edge(a, b) in shared and (a // n - b // n) % q in {1, q - 1}]
            for root in S:
                rest = list(S - {root})
                def works(choices):
                    selected = dict(zip(rest, choices))
                    return all(v in (selected.get(a), selected.get(b)) for a, b, v in demands)
                assert any(works(c) for c in product(*(blocks[a] for a in rest)))
                checked += 1
        if size < 3:
            U = {S | {b} for S in U for a in S for b in adj[a] - S}

    # Generate full maximum packings. In the odd case vary the hole label,
    # the old triangle residue and the translation on alternate matched labels.
    def schedule(b, z, delta):
        chosen = set()
        if q % 2:
            chosen = {T for T, B in old.items() if B // n == b and sum(T) % t == z}
            zero = [(b + idx) % q for idx in range(1, q, 2)]
        else:
            zero = list(range(0, q, 2))
        for v, i, j in product(points, I, I):
            P = clone(v, i, j)
            def add(d, k, h):
                y = outgoing[v][d][1]
                w = outgoing[v][(d + 1) % q][1]
                T = triangle(P, clone(y, j, k % t), clone(w, j, h % t))
                assert T in links and T not in chosen
                chosen.add(T)
            if q % 2:
                shifts = [z - i - j + (delta if (d - 1) % q in zero else 0) for d in L]
                for d in L:
                    e = (d + 1) % q
                    for k in range(int(d not in zero), (t + 1) // 2):
                        add(d, shifts[d] + k, shifts[e] - k)
            else:
                for d, k in product(zero, I):
                    add(d, k, i + k)
        use = Counter(e for T in chosen for e in sides(T))
        assert max(use.values()) == 1 and all(e in use for e in tags if len(tags[e]) == 2)
        assert 2 * len(chosen) == 3 * M - (q % 2) * n * t**2
        return chosen

    if q % 2:
        possible = set()
        forced = triangles.copy()
        for args in product(L, I, I):
            solution = schedule(*args)
            possible.update(solution)
            forced.intersection_update(solution)
        assert possible == triangles and not forced
    else:
        solution = schedule(0, 0, 0)
        assert old.keys().isdisjoint(solution)
    print(f"C{q} t={t} vertices={len(graph)} edges={len(tags)} triangles={len(triangles)} "
          f"M={M} maximum={len(solution)} rooted_supports={checked}")


def moments():
    """Check a nonbipartite label graph C5 square K2 with rational arithmetic."""
    pattern = [1, -1, 1, -1, 1]
    vec = {2 * d + layer: [pattern[(i + d) % 5] * pattern[(j + layer) % 5]
                           for i, j in product(range(5), repeat=2)]
           for d, layer in product(range(5), range(2))}
    labels = list(vec)
    adjacent = {edge(b, b ^ 1) for b in labels} | {edge(b, (b + 2) % 10) for b in labels}
    lam = Fraction(3, 5)
    for h in (1, 2, 3):
        def power(z):
            return z**(2*h) + 2*h * z * lam**(2*h-1)
        beta = -power(-lam) / (power(1) - power(-lam))
        P = {}
        for b, d in product(labels, repeat=2):
            inner = Fraction(sum(x*y for x, y in zip(vec[b], vec[d])), len(vec[b]))
            P[b, d] = beta**2 + beta*(1-beta)*power(inner)/power(1)
            if b == d:
                assert P[b, d] == beta
            elif edge(b, d) in adjacent:
                assert inner == -lam and P[b, d] == 0
            assert 0 <= P[b, d] <= beta < Fraction(1, 2)
        # Adjoin the deterministic 1 at index -1 and check PSD by congruence.
        for b in labels:
            P[b, -1] = P[-1, b] = beta
        P[-1, -1] = Fraction(1)
        inds = [-1] + labels
        A = P.copy()
        for i, b in enumerate(inds):
            rest = inds[i+1:]
            if not A[b, b]:
                assert all(not A[b, j] for j in rest)
                continue
            assert A[b, b] > 0
            for c, d in product(rest, repeat=2):
                A[c, d] -= A[c, b] * A[b, d] / A[b, b]
        # Reconstruct atoms by Mobius inversion. Use the largest admissible
        # triple value, in contrast to the smaller endpoint in auxiliary.py.
        count = 0
        for indices in combinations_with_replacement(inds, 3):
            S = sorted(set(indices) - {-1})
            mu = {(): Fraction(1), **{(b,): beta for b in S}}
            mu.update({pair:P[pair] for pair in combinations(S, 2)})
            if len(S) == 3:
                vals = [P[pair] for pair in combinations(S, 2)]
                mu[tuple(S)] = min(*vals, 1 - 3*beta + sum(vals))
            atoms = {}
            for subset in sorted(mu, key=len, reverse=True):
                value = mu[subset] - sum(w for J,w in atoms.items() if set(subset) < set(J))
                assert value >= 0
                atoms[subset] = value
            assert sum(atoms.values()) == 1
            for b, d in product(indices, repeat=2):
                assert sum(w for J, w in atoms.items()
                           if {b, d} - {-1} <= set(J)) == P[b, d]
            if any(set(e) <= set(S) for e in adjacent):
                assert not atoms[tuple(S)]
            count += 1
        print(f"C5 square K2 h={h} beta={beta} psd_size={len(inds)} projected_triples={count}")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('This test requires assertions.')
    projected_residues()
    small_graph(41, (0, 1, 7, 15), 2)
    small_graph(59, (0, 1, 7, 28, 51), 3)
    moments()
