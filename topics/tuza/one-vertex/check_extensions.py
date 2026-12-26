"""Local finite checks of the four Tuza extensions. Python 3.9+, no packages."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def pairs(V):
    return set(combinations(sorted(V), 2))


def degree(v, E):
    return sum(v in e for e in E)


def subsets(V, lo=0, hi=None):
    stop = len(V) if hi is None else min(hi, len(V))
    for r in range(lo, stop + 1):
        for S in combinations(V, r):
            yield frozenset(S)


def linear_families(candidates, family=()):
    """No pair of points can occur in two distinct units."""
    for i, U in enumerate(candidates):
        if all(len(U & W) <= 1 for W in family):
            yield family + (U,)
            yield from linear_families(candidates[i+1:], family + (U,))


def projections():
    # The five simple graphs with three edges and no isolated vertices.
    for text in ['ab ac bc', 'xa xb xc', 'ab bc cd', 'ax bx cd', 'ab cd ef']:
        S = set(text.replace(' ', ''))
        D = {tuple(sorted(e)) for e in text.split()}
        R = []
        for U in subsets(S, 2, 5):
            if pairs(U) & D:
                continue
            # For each outside vertex x, at most one old neighbor in the
            # clique, plus j new neighbors, expose at most j(j+1)/2 edges.
            js = [sum(tuple(sorted([x, v])) in D for v in U) for x in S - U]
            if sum(j*(j+1)//2 for j in js) >= 3:
                R.append(U)
        counts = Counter()
        for family in linear_families(R):
            counts['families'] += 1
            missing = S - set.union(set(), *family)
            # A free tip inside S needs two old unsupported arms. One off S
            # must be in at least one unit, which must omit both ends.
            known = set.union(set(), *(pairs(U) for U in family))
            if any(all(set(e) & U for U in family)
                   and not any(not pairs([*e, t]).difference({e}) & (known | D)
                               for t in S - set(e)) for e in D):
                counts['no free tip'] += 1
                continue
            # If every other unit intersects U on S, then U has q-|U|
            # positions off S occurring in no other unit. Each such
            # position needs 6-q extra neighbors in S minus U.
            if any(all(W & U for W in family)
                   and all((q - len(U))*(6 - q) > len(S - U)
                           for q in (4, 5) if q >= len(U)) for U in family):
                counts['private positions'] += 1
                continue
            # Every missing point has at most one old neighbor per unit.
            if any(len(family) + len(missing) - 1 + degree(v, D) < 5
                   for v in missing):
                counts['outside degrees'] += 1
                continue
            raise AssertionError((D, family))
        print('Three deletions', text, len(R), dict(counts))


def supports():
    yield 'wheel', {tuple(sorted([v, (v+1) % 5])) for v in range(5)} | {
        (v, 5) for v in range(5)}, 5
    yield 'missing', pairs(range(5)) - {(0, 1)}, None
    for order, size in [(4, 1), (4, 2), (4, 3), (5, 1)]:
        for sizes in product((4, 5), repeat=size):
            cliques = [set(range(order))]
            n = order
            for i, q in enumerate(sizes, 1):
                cliques.append({0, i, *range(n, n + q - 2)})
                n += q - 2
            private = sum(sum(v in C for C in cliques) == 1 for v in range(n))
            E = set.union(*(pairs(C) for C in cliques))
            yield (order, sizes), E, private


def degree_checks():
    """Assume F induces P on its support. Each outside neighbor set
    is independent there. Restoring either deletion gives an outside
    vertex at most two more neighbors, hence at least three are old."""
    counts = Counter()
    for name, E, _ in supports():
        counts['shapes'] += 1
        V = set.union(*(set(e) for e in E))
        independent = [I for I in subsets(V) if not pairs(I) & E]
        outside = [I for I in independent if len(I) >= 3]
        d = {v: degree(v, E) for v in V}
        for e, f in combinations(pairs(V) - E, 2):
            counts['pair inside'] += 1
            assert any(d[v] + (v in e) + (v in f) < 5 for v in V), (name, e, f)
        for I in outside:
            for endpoints in combinations(V - I, 2):
                counts['one exterior'] += 1
                assert any(d[v] + (v in I) + (v in endpoints) < 5 for v in V)
        # The triangle meets P in R and has 3-|R| outside vertices.
        # They are interchangeable. No old edge between them can survive.
        for R in independent:
            if len(R) > 3:
                continue
            choices = [I for I in outside if not I & R]
            for arms in combinations_with_replacement(choices, 3-len(R)):
                counts['triangle extensions'] += 1
                if any(d[v] + 2*(v in R) + sum(v in I for I in arms) < 5
                       for v in V):
                    continue
                # Each old edge vx to an outside vertex x needs a triangle
                # with a new edge at x and a further neighbor of v in T.
                counts['degree feasible'] += 1
                assert any(sum(v in I for I in arms) == 1
                           and not any(tuple(sorted([v, t])) in E for t in R)
                           for v in V - R), (name, R, arms)
    print('Extensions of the support', dict(counts))


def unavoidable_exposures():
    # Unit U of F-g. The restored g joins a to b off U. Vertex b has
    # exactly one other neighbor p in U. Vertices of T outside U are
    # interchangeable. At most one is b.
    counts = Counter()
    a, p = 0, 1
    for q in (4, 5):
        U = set(range(q))
        for t in U:
            options = list(subsets(U - {t}, 0, 1))
            for b_in_T in (False, True):
                if b_in_T and t in {a, p}:
                    continue
                for first in ([{a, p}] if b_in_T else options):
                    for second in options:
                        counts['local positions'] += 1
                        exposed = {(a, p)} | {tuple(sorted((t, v))) for v in first | second}
                        if len(exposed) < 3 or set.union(*map(set, exposed)) != U:
                            continue
                        if q == 4:
                            if set.intersection(*map(set, exposed)):
                                continue
                            # The remaining vertex belongs to no other
                            # old triangle and requires two more neighbors.
                            z, = U - {a, p, t}
                            assert z not in first or z not in second
                        else:
                            counts['five-clique cover cases'] += 1
                            assert len({t, a, p}) == 3 and not b_in_T
                            cover = {(a, p)} | pairs(U - {a, p})
                            assert exposed <= cover
                            assert all(pairs(T) & cover for T in combinations(U, 3))
    print('Unavoidable edge and a triangle', dict(counts))


def links_at_private_positions():
    """Project T and up to two further changes onto a single link.
    Any vertex outside the original nontrivial component needs two
    incidences, so five additions allow at most five such vertices."""
    counts = Counter()
    exceptions = set()
    for kind, size, old in [('rim', 3, {(0, 1), (1, 2)}),
                            ('K4', 3, pairs(range(3))),
                            ('K5', 4, pairs(range(4)))]:
        L = set(range(size))
        for n in [5, 7, 8, 9]:
            if n > size + 5:
                continue
            V = set(range(n))
            for T in subsets(V, 0, 3):
                if pairs(T) & old:
                    continue
                for D in subsets(pairs(V) - old - pairs(T), 0, 2):
                    counts['link placements'] += 1
                    new = D | pairs(T)
                    H = old | new
                    if n == 5 and len(H) < 9:
                        continue
                    if any(degree(v, H) < 2 for v in V):
                        continue
                    if kind != 'rim' and sum(degree(v, new) > 0 for v in L) < size-1:
                        continue
                    # Shi's endpoint condition restricted to single-edge
                    # matchings. Two ends cannot have one common remaining
                    # neighbor and no other neighbors.
                    if any(len(set.union(*(set(e) for e in H if a in e or b in e))) == 3
                           for a, b in H):
                        continue
                    counts['exceptions'] += 1
                    assert kind == 'K5' and n == 5 and 4 in T
                    assert len(T & L) == 1 and len(D) == 2
                    assert all(4 in e and set(e)-{4} <= L-T for e in D)
                    exceptions.add((n, kind, len(T), len(D)))
    assert exceptions == {(5, 'K5', 2, 2)}
    print('Shi private vertices', dict(counts))


def isolated_projections():
    T = {0, 1, 2}
    counts = Counter()
    for s in range(4, 8):
        S = set(range(s))
        for changes in combinations(pairs(S)-pairs(T), 2):
            D = set(changes)
            if set.union(T, *map(set, D)) != S:
                continue
            counts['five-edge deletions'] += 1
            R = [U for U in subsets(S, 2, 4)
                 if len(U & T) == 1 and not pairs(U) & D
                 and all(len(set(e) & (U - T)) == 1 for e in D)]
            for family in linear_families(R):
                counts['projection families'] += 1
                known = set.union(*(pairs(U) for U in family))
                if any(sum(tuple(sorted((v, u))) in known for u in U) > 1
                       for U in family for v in S - U):
                    continue
                # A 2-point projection needs a partner sharing an off-S
                # position. It cannot meet that partner again on S.
                two = [U for U in family if len(U) == 2]
                three = [U for U in family if len(U) == 3]
                if two:
                    assert len(set.union(*map(set, D))) == 3
                    assert len(three) <= 1
                    if len(two) > len(three) or two[0] & three[0]:
                        continue
                q = len(family)
                union = len(set.union(set(), *family))
                counts['surviving'] += 1
                assert union >= q + 2 + (q > 1), (S, D, family)
                for eps in ([0, 1, 2] if s == 5 else [0]):
                    min_private = 6 if eps == 2 else 5
                    if min_private <= s - union + q + eps:
                        counts['equality'] += 1
                        assert (s, q, union, eps) == (7, 1, 3, 0)
    print('Shi isolated units', dict(counts))


def density():
    counts = Counter()
    for name, E, b in supports():
        if name != 'wheel' and (name == 'missing' or (name[0] == 4 and len(name[1]) < 3)):
            continue
        if b > 7:
            continue
        V = set.union(*(set(e) for e in E))
        alpha = max(len(I) for I in subsets(V) if not pairs(I) & E)
        bound = 2 if b == 5 or name[0] == 5 else 4
        assert alpha <= bound
        for f in range(8 - b):
            n = len(V) + f
            m = len(E) + f*bound + f*(f-1)//2 + 5
            counts['no isolated unit'] += 1
            if 12*m >= 35*n:
                counts['degree sum exception'] += 1
                assert name == (5, (5,)) and (n, m) == (8, 24)
                # 7n - 2u <= 2m and u <= n-5 for nonempty independent
                # sets of vertices of degree five give a contradiction.
                assert 7*n - 2*(n-5) > 2*m
        if b == 5:
            counts['one isolated unit'] += 1
            assert 12*(len(E) + 3 + 3*bound + 5) < 35*(len(V) + 3)
    print('Shi final edge counts', dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled. Run without -O.')
    projections()
    degree_checks()
    unavoidable_exposures()
    links_at_private_positions()
    isolated_projections()
    density()
