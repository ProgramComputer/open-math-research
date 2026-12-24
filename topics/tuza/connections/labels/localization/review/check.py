"""Independent checks of the exchanges and the six examples. Python 3.10+."""
from collections import Counter
from itertools import combinations, permutations, product

I = range(3)


def edges(vertices):
    return frozenset(combinations(sorted(vertices), 2))


def full(vertex_set):
    """Edge sets of all full packings of a 4- or 5-clique."""
    faces = [edges(f) for f in combinations(vertex_set, 3)]
    if len(vertex_set) == 4:
        return faces
    assert len(vertex_set) == 5
    return [a | b for a, b in combinations(faces, 2) if a.isdisjoint(b)]


def local():
    """Normalize a packed spoke to 01, with terminal (or common tip) 0."""
    spoke = (0, 1)
    # Store all choices for the two units meeting a repeated terminal.
    # A is the optional edge shared with a private unit, disjoint from 01.
    # H is the optional unused edge shared by the two terminal units.
    rows = []
    for n in (4, 5):
        all_edges = edges(range(n))
        packs = full(range(n))
        assert len(packs) == (4 if n == 4 else 15)
        for a, b in combinations(all_edges, 2):
            assert any(a not in p and b not in p for p in packs) == (
                n == 5 or not set(a).isdisjoint(b))
        free = [p for p in packs if spoke not in p]
        originals = [p for p in packs if spoke in p]
        for p in originals:
            unused = all_edges - p
            at_zero = {e for e in unused if 0 in e}
            disjoint = {e for e in unused if set(e).isdisjoint(spoke)}
            if n == 4:
                assert len(disjoint) == 1 and all(disjoint <= q for q in free)
                assert any(all(0 not in e for e in q) for q in free)
            else:
                center, = (v for v in range(n) if sum(v in e for e in p) == 4)
                assert len(disjoint) == (2 if center in spoke else 0)
                assert len(at_zero) == (0 if center == 0 else 2)
            # All possible private reservations, and the common-tip ones.
            for possible in (disjoint, at_zero):
                for chosen in possible:
                    assert any(not q & (possible - {chosen}) for q in free)
            for a, h in product(disjoint | {None}, at_zero | {None}):
                uses_h = {h in q for q in free if a not in q}
                assert bool(uses_h) == (a is None or n == 5)
                rows.append((a is not None, h is not None, uses_h))
        print(f'K{n}: {len(packs)} full packings, {len(originals)} contain 01')
    rows.append((False, False, {False}))  # unused spoke, no change
    count = 0
    for (a, h, ps), (b, g, qs) in product(rows, repeat=2):
        if (a and b) or h != g or not ps or not qs:
            continue
        assert any(not (x and y) for x, y in product(ps, qs))
        count += 1
    print(f'Repeated terminal: {count} nonblocked ordered pairs')


def lists(sizes, sofar=(), fresh=0):
    """All edge-equality patterns up to renaming. Each pair shares at most one."""
    q = len(sofar)
    if q == len(sizes):
        yield sofar
        return
    for size in sizes[q]:
        for n in range(size + 1):
            for old in combinations(range(fresh), n):
                nxt = fresh + size - n
                row = frozenset(old) | frozenset(range(fresh, nxt))
                if any(len(row & s) > 1 for s in sofar):
                    continue
                # In the six-list test, terminal i can meet only private i.
                if q >= 3 and any(row & s for j, s in enumerate(sofar) if j != q-3):
                    continue
                yield from lists(sizes, sofar + (row,), nxt)


def representatives(sets):
    for rep in product(*(s or {-1-i} for i, s in enumerate(sets))):
        if len(set(rep)) == len(rep):
            yield rep


def common_tip():
    counts = Counter()
    for sets in lists([(0, 2)] * 6):
        assert any(representatives(sets)), sets
        counts[sum(bool(s) for s in sets)] += 1
    print('Common tip, patterns by number of active units:', [counts[i] for i in range(7)])


def admissible(s, blocks):
    # blocks[i] = (j, e) if incoming j -> i is blocked on choice e.
    # Apply the common-source separation only when the blocks can coexist.
    for i, k in combinations(I, 2):
        if not blocks[i] or not blocks[k]:
            continue
        j, e = blocks[i]
        h, d = blocks[k]
        if j == h and e != d:
            if s[j] & (s[i] | s[k]) or e in s[k] or d in s[i]:
                return False
    return True


def routes(rep, blocks):
    banned = {(j, i) for i in I if blocks[i] for j, e in [blocks[i]] if e == rep[i]}
    for dest in product(*({0, 1, 2} - {j} for j in I)):
        if any((j, dest[j]) in banned for j in I):
            continue
        if len(set(dest)) == 3:
            yield 'cycle'
        else:
            # Accept a double only with the tip separation guaranteed
            # by two reciprocal blocks, even if other doubles could work.
            a, b = next((a, b) for a, b in combinations(I, 2) if dest[a] == dest[b])
            if (a, b) in banned and (b, a) in banned:
                yield 'double'


def distinct_tips():
    counts = Counter()
    for s in lists([(0, 1, 2)] * 3):
        reps = list(representatives(s))
        incoming = [[None] + [(j, e) for j in I if j != i for e in s[i]] for i in I]
        for blocks in product(*incoming):
            if not admissible(s, blocks):
                continue
            cases = set()
            for i, j, k in permutations(I):
                if len(s[i]) != 1 or len(s[k]) != 1:
                    continue
                if s[i] == s[k]:
                    cases.add(1)
                if len(s[j]) == 2 and s[j] == s[i] | s[k]:
                    cases.add(2)
                if blocks[i] and blocks[k] and blocks[i][0] == blocks[k][0] == j:
                    cases.add(3)
            usable = {r: set(routes(r, blocks)) for r in reps}
            good = [r for r in reps if usable[r]]
            assert bool(good) != bool(cases), (s, blocks, cases, usable)
            if cases:
                counts[f'first applicable case {min(cases)}'] += 1
                continue
            counts['augmentable'] += 1
            for r in reps:
                if 'cycle' in usable[r]:
                    counts['cyclic'] += 1
                elif 'double' in usable[r]:
                    counts['reciprocal only'] += 1
                else:
                    assert any(sum(a != b for a, b in zip(r, v)) == 1 for v in good)
                    counts['one change needed'] += 1
    for key, count in sorted(counts.items()):
        print(f'Distinct tips, {key}: {count}')


def four_clique_sweep():
    """Direct graph search with 0 or 1 attached K4 on each of nine spokes.

    Each auxiliary pair is fresh except for prescribed equality. It can repeat
    on private spokes or on one private spoke and one terminal at its index.
    """
    demand = edges(I)
    owners = [({0, 1, 2} - {i}) | {6+i} for i in I]
    pages = [o | {3+i} for i, o in enumerate(owners)]
    status = Counter()
    for s in lists([(0, 1)] * 3):
        private = {(6+i, 3+i): next(iter(row)) for i, row in enumerate(s) if row}
        eligible = {i: next(iter(row)) for i, row in enumerate(s) if row and s.count(row) == 1}
        keys = [(i, 3+j) for i in I for j in I if j != i]
        choices = [[None, 3+n] + ([eligible[i]] if i in eligible else [])
                   for n, (i, _) in enumerate(keys)]
        for cols in product(*choices):
            terminal = {q: c for q, c in zip(keys, cols) if c is not None}
            if len(set(terminal.values())) != len(terminal):
                continue
            attached = private | terminal
            if {t for u, t in attached} != {3, 4, 5}:
                continue
            units = [{u, t, 9+2*c, 10+2*c} for (u, t), c in attached.items()]
            cliques = pages + units
            graph = set().union(*map(edges, cliques))
            chosen = owners + [{u, t, 9+2*c} for (u, t), c in attached.items()]
            used = set().union(*map(edges, chosen))
            assert len(used) == 3 * len(cliques) and used <= graph
            assert all(len(edges(u) & used) == 3 for u in units)
            assert all(len(edges(w) & used) > 3 for w in pages)
            # Check that the only extra triangle is the demand.
            neighbors = {v: set() for v in set().union(*cliques)}
            for a, b in graph:
                neighbors[a].add(b)
                neighbors[b].add(a)
            triangles = sum(len(neighbors[a] & neighbors[b]) for a, b in graph)
            within = {edges(t) for u in cliques for t in combinations(u, 3)}
            assert demand not in within and len(within) == 4 * len(cliques)
            assert triangles == 3 * (len(within) + 1)
            # Capacity forces a larger packing to take D and one face per K4.
            # Try all faces, choosing a fresh edge-disjoint one at every step.
            options = [full(u) for u in cliques]

            def improve(n, taken):
                return n == len(options) or any(
                    improve(n + 1, taken | f) for f in options[n] if not taken & f)

            first = len(set(private.values())) < len(private)
            third = any(all(i in eligible and terminal.get((i, 3+j)) == eligible[i]
                            for i in I if i != j) for j in I)
            assert improve(0, demand) == (not first and not third), attached
            status[1 if first else 3 if third else 0] += 1
    print('Concrete K4 graphs, augmentable / case 1 / case 3:', [status[i] for i in (0, 1, 3)])


def example(case, complete):
    # Terminals 0..2, tips 3..5 and private vertices 6..8.
    # The named vertices a,b,c,d are 9,10,11,12.
    demand = edges(I)
    owners = [frozenset(({0, 1, 2} - {i}) | {6+i}) for i in I]
    blocks = [owner | {3+i} for i, owner in enumerate(owners)]
    chosen = owners[:]

    def attach(spoke, pair):
        blocks.append(frozenset((*spoke, *pair)))
        chosen.append(frozenset((*spoke, pair[0])))

    a, b, c, d = range(9, 13)
    attach((3, 6), (a, b))
    attach((4, 7), [(a, b), (a, c), (c, d)][case-1])
    if case == 2:
        blocks.append(frozenset((5, 8, a, b, c)))
        chosen.extend([frozenset((5, 8, a)), frozenset((8, b, c))])
    else:
        attach((0, 5), (a, b) if case == 3 else (c, d))
        if case == 3:
            attach((1, 5), (c, d))
    spokes = [[tuple(sorted([v, 3+i])) for v in sorted(owners[i])] for i in I]
    if complete:
        for z, s in enumerate(sum(spokes, [])):
            if not any(set(s) <= tri for tri in chosen):
                attach(s, (13 + 2*z, 14 + 2*z))

    graph = set().union(*map(edges, blocks))
    vertices = sorted(set().union(*blocks))
    used = set().union(*map(edges, chosen))
    assert len(used) == 3 * len(chosen) and used <= graph
    triangles = [edges(t) for t in combinations(vertices, 3) if edges(t) <= graph]
    for tri in triangles:
        assert sum(tri <= edges(u) for u in blocks) == (0 if tri == demand else 1)
    # Improvement requires D and full packings in every displayed clique.
    assert len(chosen) == sum(len(u) - 3 for u in blocks)
    assert len(chosen) == ([12, 13, 12] if complete else [6, 7, 7])[case-1]
    possible = [demand]
    for u in blocks:
        possible = [p | q for p in possible for q in full(u) if not p & q]
    assert not possible
    # Recover all units directly from graph edges and chosen faces.
    units = []
    for n in (4, 5):
        for u in combinations(vertices, n):
            if edges(u) <= graph and len(edges(u) - used) == n-1:
                if sum(f <= set(u) for f in chosen) == n-3:
                    units.append(frozenset(u))
    assert set(units) == set(blocks[3:])
    assert [f for f in chosen if not any(f <= u for u in units)] == owners
    residual = graph - set().union(*map(edges, owners))
    assert all(s in residual for s in sum(spokes, []))
    multi = [tri for tri in triangles if sum(bool(tri & edges(o)) for o in owners) >= 2]
    assert multi == [demand]
    if complete:
        assert all(s in used for s in sum(spokes, []))
    else:
        assert sum(row[-1] in used for row in spokes) == (3 if case == 2 else 2)

    def label(s):
        for u in units:
            if s in used and s in edges(u) and len(u) == 4:
                e, = edges(u - set(s))
                if any(e in edges(other) for other in units if other != u):
                    return e
        return None

    private = [label(row[-1]) for row in spokes]
    assert private == [(a, b), [(a, b), (a, c), (c, d)][case-1], None]
    assert [sum(label(s) is not None for s in row) for row in spokes] == [1, 1, 2*(case == 3)]
    if case == 2:
        large, = (u for u in units if len(u) == 5)
        assert {e for e in edges(large) - used if set(e).isdisjoint((5, 8))} == set(private[:2])
    if case == 3:
        assert [label((i, 5)) for i in (0, 1)] == private[:2]
    print(f'Example {case}, all packed={complete}: {len(triangles)} triangles, maximum {len(chosen)}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled')
    local()
    common_tip()
    distinct_tips()
    four_clique_sweep()
    for complete in (False, True):
        for case in (1, 2, 3):
            example(case, complete)
