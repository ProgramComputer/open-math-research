"""Independent local checks for the route review. Python 3.10+, with assertions."""

from collections import Counter
from functools import lru_cache
from itertools import combinations


def edges(points):
    return frozenset(frozenset(pair) for pair in combinations(points, 2))


def units():
    for n in (4, 5):
        vertices = range(n)
        all_edges = edges(vertices)
        faces = [edges(t) for t in combinations(vertices, 3)]
        max_packings = [frozenset().union(*p)
                        for p in combinations(faces, n - 3)
                        if len(frozenset().union(*p)) == 3 * (n - 3)]
        counts = Counter()
        for old in max_packings:
            for length in (1, 2):
                for requests in combinations(all_edges, length):
                    if not set.intersection(*(set(e) for e in requests)):
                        continue
                    required = old.intersection(requests)
                    if not required:
                        continue
                    costs = [len(new - old) for new in max_packings
                             if not new.intersection(requests)]
                    cost = min(costs)
                    assert cost <= 2 * len(required)
                    counts[length, len(required), cost] += 1
        print("K", n, "packings", len(max_packings), "request costs", sorted(counts.items()))


def graph_cliques(graph, size):
    vertices = frozenset().union(*graph)
    return [t for t in combinations(sorted(vertices), size) if edges(t) <= graph]


def packing_and_cover(graph):
    triangles = list(map(edges, graph_cliques(graph, 3)))
    # Split into sets of triangles using or avoiding a most frequent edge.
    @lru_cache(None)
    def pack(fs):
        if not fs:
            return 0
        pivot = Counter(e for f in fs for e in f).most_common(1)[0][0]
        avoid = pack(tuple(f for f in fs if pivot not in f))
        use = 1 + max(pack(tuple(g for g in fs if g.isdisjoint(f)))
                      for f in fs if pivot in f)
        return max(avoid, use)

    @lru_cache(None)
    def cover(fs):
        if not fs:
            return 0
        return 1 + min(cover(tuple(f for f in fs if e not in f)) for e in fs[0])

    return len(triangles), pack(tuple(triangles)), cover(tuple(triangles))


def two_options():
    graph = frozenset().union(*(edges(('p', b, z)) for b, a in zip('123', 'abc')
                               for z in ('x', 'y', a)))
    tested = []
    for count in range(4):
        for request in combinations('abc', count):
            after = graph - {frozenset(('p', z)) for z in request}
            tested.append(packing_and_cover(after)[1])
    assert tested == [3] * 7 + [2]
    print("Two options", tested)


def mixed():
    graph = frozenset().union(*(edges(q) for q in (
        'abc', 'acx', 'acy', 'acz', 'aijt', 'biku', 'jtpq', 'kupq', 'atmn', 'buol')))
    owners = ('abc', 'aij', 'bik', 'jtp', 'kup', 'atm', 'buo')
    packed = frozenset().union(*map(edges, owners))
    assert len(packed) == 3 * len(owners) and packed <= graph
    assert not graph_cliques(graph, 5)
    units = [q for q in graph_cliques(graph, 4) if len(edges(q) & packed) == 3]
    assert set(map(frozenset, units)) == set(map(frozenset, ('jtpq', 'kupq', 'atmn', 'buol')))
    exceptional = [o for o in owners if not any(set(o) <= set(q) for q in units)]
    assert exceptional == ['abc', 'aij', 'bik']
    residual = graph - frozenset().union(*map(edges, exceptional))
    vertices = frozenset().union(*graph)

    def pages(e):
        return {z for z in vertices - e if edges(e | {z}) - {e} <= residual}

    assert pages(frozenset('ac')) == set('xyz')
    assert not pages(frozenset('ab')) and not pages(frozenset('bc'))
    marked = []
    for o, t in [('aij', 't'), ('bik', 'u')]:
        assert all(pages(e) == {t} for e in edges(o))
        marks = {e for e in edges(o) if (set(o) - e) | {t} in packed}
        assert len(marks) == 2
        marked.append(marks)
    touching = {e for e in edges('abc') - {frozenset('ac')}
                for a in marked[0] for b in marked[1] if len(e | a | b) == 3}
    assert touching == {frozenset('ab')}
    result = packing_and_cover(graph)
    assert result[:2] == (29, 7)
    print("Mixed vertices", len(vertices), "edges", len(graph),
          "triangles / packing / cover", result, "h", len(touching))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    units()
    two_options()
    mixed()
