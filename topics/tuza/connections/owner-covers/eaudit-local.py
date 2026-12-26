"""Independent local tests for equal-repaired.md. Standard Python, assertions on.

Vertices are powers of two. An edge is their bitwise union. A packing is the
set of its used edges. Search all edge-disjoint triangle families directly.
"""
from collections import Counter
from itertools import combinations, permutations, product


def sides(vertices):
    return frozenset(a | b for a, b in combinations(vertices, 2))


def maxima(vertices):
    triangles = [sides(t) for t in combinations(vertices, 3)]
    live = {frozenset()}
    for t in triangles:
        live |= {p | t for p in live if t.isdisjoint(p)}
    limit = max(map(len, live))
    return tuple(p for p in live if len(p) == limit)


def check_source(old, all_packings, unused, first, second, counts):
    req = first | second
    options = [p - old for p in all_packings if req not in p and len(p - old) == 2]
    # Only use the two standard types: incident, or one at each end.
    options = [c for c in options if max(c) & min(c)
               or all(any(e & v for e in c) for v in (first, second))]
    assert options
    # Each root has <=1 possible contact. Use 0 for none.
    for j, i in product([0, *unused], repeat=2):
        if j & i:
            continue
        regular = {i, j} - {0}
        assert any(len(c & regular) <= 1 for c in options)
        if not (j | i) & first:
            # Neither root sees r. Allow one additional avoidance at r.
            for ra in unused:
                if ra & first:
                    assert any(ra not in c and len(c & regular) <= 1 for c in options)
                    counts['neither root'] += 1
        if not j or j & first:
            # A single contact at J (including any P overlap) must touch r.
            assert any(j not in c and len(c & regular) <= 1 for c in options)
            counts['J sees r'] += 1
        # Repaired E. A switch edge avoids both ends and the regular contacts.
        for switch in unused:
            if switch & (req | j | i):
                continue
            assert any(len(c & (regular | {switch})) <= 1 for c in options)
            counts['E switch'] += 1
        if j & first:
            continue
        # Rooted E, source B. Allow up to two obstruction edges, possibly
        # equal or incident. A possible required avoidance at ra replaces
        # the contact through I because the overlap at A_I is unique.
        candidates = [e for e in unused if not e & (first | j | i)]
        for block in (set(p) - {0} for p in product([0, *candidates], repeat=2)):
            def acceptable(c):
                return len(c & regular) <= 1 and not (c & regular and c & block)
            assert any(acceptable(c) for c in options)
            if i & first:
                assert any(i not in c and acceptable(c) for c in options)
            counts['rooted E source B'] += 1


def check(n):
    vertices = tuple(1 << k for k in range(n))
    edges = sides(vertices)
    all_packings = maxima(vertices)
    counts = Counter()
    for old in all_packings:
        unused = edges - old
        def forced(*blocked):
            return frozenset.intersection(*(p for p in all_packings if p.isdisjoint(blocked)))

        for a, b in permutations(vertices, 2):
            if a | b in old:
                check_source(old, all_packings, unused, a, b, counts)

        for J, r, t in permutations(vertices, 3):
            if r | t in old and J | r in unused:
                assert any(r | t not in p and J | r in p and
                           sum(bool(e & J) for e in p) == 2 for p in all_packings)
                counts['rooted E'] += 1
            if {J | t, r | t} & old:
                # P. Interchanging r and t gives the N rule of Section 2.
                for q in set(vertices) - {J, r, t}:
                    assert any(not p & {J | t, r | t} and
                               {e for e in p if J & e} == {J | r, J | q}
                               for p in all_packings)
                    if r | t in old and J | q in unused and J | q in forced(r | t):
                        counts['mandatory Jq'] += 1
                counts['P or N'] += 1

        for e in unused:
            f = forced(e)
            assert f == {g for g in old if n == 4 and not g & e}
            counts['one conflict'] += 1
        for a, b in combinations(edges, 2):
            if a & b:
                assert any(p.isdisjoint({a, b}) for p in all_packings)
                counts['incident pair'] += 1
            elif a in unused and b in unused:
                f = forced(a, b)
                assert n == 5
                center, = set(vertices) - {v for v in vertices if (a | b) & v}
                assert f == {g for g in old if g & center}
                counts['centered remote pair'] += 1
                for J in set(vertices) - {center}:
                    assert {g for g in f if g & J} == {J | center}
                    counts['disjoint root plus remote'] += 1
    print('K', n, 'maximal-size packings', len(all_packings), dict(sorted(counts.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in (4, 5):
        check(n)
