"""Verify the girth-five obstruction to propagation. Python 3.8+, standard library."""

from collections import Counter, defaultdict
from itertools import combinations, permutations


def edges(vertices):
    return frozenset("".join(pair) for pair in combinations(sorted(vertices), 2))


def triangles(vertices, graph):
    return ["".join(t) for t in combinations(vertices, 3) if edges(t) <= graph]


def packing_counts(triples):
    """Generate every edge-disjoint subfamily once, in increasing index order."""
    edge_sets = [edges(t) for t in triples]
    counts = Counter()

    def visit(start, occupied, size):
        counts[size] += 1
        for i in range(start, len(edge_sets)):
            if occupied.isdisjoint(edge_sets[i]):
                visit(i + 1, occupied | edge_sets[i], size + 1)

    visit(0, set(), 0)
    return [counts[k] for k in range(max(counts) + 1)]


def cycle_exists(graph, heads, n):
    for path in permutations(heads, n):
        if all(edges((path[i - 1], path[i])) <= graph for i in range(n)):
            return True
    return False


def check():
    heads = "abcdefhj"
    exterior = "PQSTVW"
    owners = "acT abP afQ bdQ ceV deT ahS cjW".split()
    extra = "abQ afT ceT aPS cVW".split()
    graph = set().union(*(edges(t) for t in owners + extra))
    with_x = graph.union(*(edges((h, "x")) for h in heads))
    assert len(set().union(*(edges(t) for t in owners))) == 3 * len(owners)
    assert graph & edges(heads) == {t[:2] for t in owners}
    assert not any(cycle_exists(graph, heads, n) for n in (3, 4))
    assert cycle_exists(graph, heads, 5)
    base_triangles = triangles(heads + exterior, graph)
    augmented = triangles(heads + exterior + "x", with_x)
    assert set(base_triangles) == set(owners + extra)
    assert set(augmented) == set(base_triangles) | {t[:2] + "x" for t in owners}
    for name, triples in (("F", base_triangles), ("F+xU", augmented)):
        counts = packing_counts(triples)
        print(name, "triangles", len(triples), "packing counts by size", counts)
        assert len(counts) - 1 == len(owners) == 8

    arcs = set()
    labels = defaultdict(set)
    for t in base_triangles:
        if t[1] in exterior:
            for tip in t[1:]:
                labels[t[0] + tip].add(t[1:])
        else:
            for owner in owners:
                if owner[:2] == t[:2] and t != owner:
                    for head in owner[:2]:
                        arcs.add((head + owner[2], head + t[2]))
    while any(labels[p] - labels[q] for p, q in arcs):
        for p, q in arcs:
            labels[q].update(labels[p])
    assert labels["aT"] == {"PS"}
    assert labels["cT"] == {"VW"}
    print("Girth 5, owner acT has opposite labels PS and VW.")


if __name__ == "__main__":
    check()
