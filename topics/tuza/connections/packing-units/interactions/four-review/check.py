#!/usr/bin/env python3
"""Independent check for the four-exceptional-owner lemma. Python 3.10+."""
from collections import Counter
from itertools import combinations, permutations, product

SHAPES = ("012 034 135 246", "012 034 135 245", "012 034 056 135", "012 034 056 137")
I = range(4)


def pairs(items):
    return combinations(items, 2)


def edges(vertices):
    return set(pairs(sorted(vertices)))


def owners(string):
    return tuple(frozenset(map(int, x)) for x in string.split())


def signature(groups):
    # The groups are the owner indices attached to each nonprivate vertex.
    return min(tuple(sorted(tuple(sorted(p[i] for i in g)) for g in groups))
               for p in permutations(I))


def templates():
    # A shared vertex belongs to either two or three owners after excluding
    # a common point. A group can occur at most once by edge disjointness.
    possible = tuple(pairs(I)) + tuple(combinations(I, 3))
    cases = set()
    for n in range(len(possible) + 1):
        for candidate in combinations(possible, n):
            meets = [p for g in candidate for p in pairs(g)]
            if len(meets) < 5 or len(set(meets)) != len(meets):
                continue
            if any(sum(i in g for g in candidate) > 3 for i in I):
                continue
            cases.add(signature(candidate))

    actual = set()
    for s in SHAPES:
        xs = owners(s)
        assert all(len(x) == 3 for x in xs)
        assert all(len(x & y) <= 1 for x, y in pairs(xs))
        incidence = [tuple(i for i in I if z in xs[i]) for z in set().union(*xs)]
        actual.add(signature([g for g in incidence if len(g) >= 2]))
    assert cases == actual and len(cases) == len(SHAPES)


def choices(x, xs, vertices, graph):
    # graph is the remainder on S, as a dictionary of neighbor sets.
    pages = {(e, t) for e in edges(x) for t in vertices - x
             if graph[t].issuperset(e)}
    result = []
    if not pages:
        result.append(1)
    for e in sorted(edges(x)):
        if all(base == e for base, _ in pages):
            result.append(e)   # type 2 recorded by its edge
    # With a type 3 tip outside S there are no internal pages. With a tip
    # inside S there are exactly three, one on each base, at that tip.
    if pages and not (len(pages) == 3 and len({t for _, t in pages}) == 1):
        return result
    for y in xs:
        if len(x & y) == 1 and all(graph[u] & (y - x) for u in x - y):
            return result
    return result + [3]


def cover_tables(d):
    # Bit i represents ONE subset of D, encoded by i in binary.
    # A type 3 owner needs one extra payment unless promoted.
    contains = dict.fromkeys(d, 0)
    at_most = {k: 0 for k in range(4, 9)}
    ordered = sorted(d)
    for i in range(1 << len(d)):
        flag = 1 << i
        for k in at_most:
            if i.bit_count() <= k:
                at_most[k] |= flag
        for j, edge in enumerate(ordered):
            if i & (1 << j):
                contains[edge] |= flag
    return contains, at_most


def demands(vertices, d, contains):
    # For each possible R-edge collect all two-D triangles it completes.
    # Three-D triangles (including owners) are unconditional.
    extra = {e: -1 for e in edges(vertices) - d}
    required = -1
    for z in combinations(vertices, 3):
        f = edges(z)
        if len(f & d) >= 2:
            hit = 0
            for edge in f & d:
                hit |= contains[edge]
            if f <= d:
                required &= hit
            else:
                e, = f - d
                extra[e] &= hit
    return required, extra


def check_pair_case(xs, graph, covers, contains, at_most):
    # No assumption about compatible unit requests in this test.
    bad = {}
    for i, j in pairs(I):
        failures = [(a, b) for a, b in product(edges(xs[i]), edges(xs[j]))
                    if not covers & at_most[6] & contains[a] & contains[b]]
        assert len(failures) == 1
        bad[i, j], bad[j, i] = failures[0]
    for i in I:
        assert {bad[i, j] for j in I if i != j} == edges(xs[i])
    # No clique in B can meet all four owners. Every residual unit
    # intersects S in a clique of B.
    vs = sorted(graph)
    for n in range(len(vs) + 1):
        for c in combinations(vs, n):
            if all(v in graph[u] for u, v in pairs(c)):
                assert any(x.isdisjoint(c) for x in xs)
    # Quantify over all ways to select one request for each owner. Each
    # successful pair is an edge of the compatibility graph.
    for requests in product(*(edges(x) for x in xs)):
        good = {(i, j) for i, j in pairs(I)
                if covers & at_most[6] & contains[requests[i]] & contains[requests[j]]}
        reached = {0}
        for _ in range(3):
            reached |= {u for pair in good if reached.intersection(pair) for u in pair}
        assert reached == set(I)
        # Stronger direct check. If two opposite endpoints in S are
        # distinct and nonadjacent in B, their requests cannot use one unit.
        ends = [next(iter(x.difference(e))) for x, e in zip(xs, requests)]
        assert any(ends[i] != ends[j] and ends[i] not in graph[ends[j]]
                   for i, j in good)
    return bad


def check_augmentation(xs, d, b):
    # Use 7 as a fresh name for the type 3 tip at 012. The matching
    # contains no path of two edges, so the tip must lie outside S.
    assert xs == owners("012 034 056 135")
    assert len(b) == 3 and set().union(*b) == set(range(1, 7))
    witnesses = [(1, 3, 5), (1, 2, 7)] + [(0, i, j) for i, j in b]
    packed = [edges(t) for t in witnesses]
    assert all(x.isdisjoint(y) for x, y in pairs(packed))
    needed = set().union(*packed) - d
    assert needed == set(b) | {(1, 7), (2, 7)}
    # Enumerate all possible intersections of one unit with S and the tip.
    # Its vertices inside S must form a clique in B.
    for size in range(6):
        for u in combinations(range(8), size):
            if not edges(set(u) - {7}).issubset(b):
                continue
            forbidden = needed & edges(u)
            assert len(forbidden) <= 2
            assert all(set(a) & set(c) for a, c in pairs(forbidden))


def run(shape):
    print("Owners", shape)
    xs = owners(shape)
    vertices = set().union(*xs)
    d = set().union(*(edges(x) for x in xs))
    assert len(d) == 12
    contains, at_most = cover_tables(d)
    required, extra = demands(vertices, d, contains)
    counter = Counter()
    for k in range(len(extra) + 1):
        for b in combinations(sorted(extra), k):
            counter["graphs"] += 1
            graph = {v: set() for v in vertices}
            covers = required
            for e in b:
                u, v = e
                graph[u].add(v)
                graph[v].add(u)
                covers &= extra[e]
            options = [choices(x, xs, vertices, graph) for x in xs]
            if not all(options):
                continue
            counter["admissible"] += 1
            for assignment in product(*options):
                counter["assignments"] += 1
                valid = covers
                for t in assignment:
                    if isinstance(t, tuple):
                        valid &= contains[t]
                cap = 8 - assignment.count(3)
                if valid & at_most[cap]:
                    counter["ordinary"] += 1
                    continue
                if any(t == 3 and all(valid & at_most[cap + 1] & contains[e]
                                      for e in edges(xs[i]))
                       for i, t in enumerate(assignment)):
                    counter["one"] += 1
                    continue
                assert assignment == (3, 3, 3, 3)
                bad = check_pair_case(xs, graph, valid, contains, at_most)
                check_augmentation(xs, d, b)
                counter["two"] += 1
                print("  B =", b)
                print("  failed pairs:", {(i, j): (bad[i,j], bad[j,i])
                                          for i, j in pairs(I)})
    print("  counts", dict(counter))
    return counter


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the checks are active.")
    templates()
    counts = sum((run(s) for s in SHAPES), Counter())
    print("total", dict(counts))
    assert counts["two"] == 2
    print("PASS")
