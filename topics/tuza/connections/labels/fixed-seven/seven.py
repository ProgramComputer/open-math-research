"""Check a maximum packing with seven exceptional owners and four residual demands.

Run with Python 3.10 or later and assertions enabled. Only the standard library
is needed. The search enumerates each packing of triangles outside all units.
"""
from collections import Counter
from itertools import combinations

OWNERS = [(0, 1, 8), (0, 2, 9), (0, 3, 4), (1, 2, 5), (1, 3, 6),
          (2, 4, 7), (5, 6, 7)]
LABELS = [(0, 1, 2), (3, 4, 2), (6, 7, 2), (9, 7, 2), (12, 13, 14),
          (15, 9, 6), (18, 19, 13)]
MARKS = [0, 0, 0, 5, 1, 2, 5]
OTHER = [8, 9, 4, 5, 3, 4, 7]


def edges(vertices):
    return frozenset(combinations(sorted(vertices), 2))


def edge_union(family):
    return frozenset().union(*(edges(t) for t in family))


def cliques(graph, size):
    # Increasing vertices force one occurrence of each clique.
    adj = {}
    for x, y in graph:
        adj.setdefault(x, set()).add(y)
        adj.setdefault(y, set())

    def extend(prefix, rest):
        if len(prefix) == size:
            yield prefix
        elif len(prefix) + len(rest) >= size:
            for x in sorted(rest):
                yield from extend(prefix + (x,), rest & adj[x])

    return list(extend((), set(adj)))


def check():
    tips = range(10, 17)
    core = [(*o, t) for o, t in zip(OWNERS, tips)]
    units = [(x, t, 20 + 2*l, 21 + 2*l)
             for o, t, ls in zip(OWNERS, tips, LABELS) for x, l in zip(o, ls)]
    graph = edge_union(core + units)
    packing = OWNERS + [u[:3] for u in units]
    used = edge_union(packing)
    assert len(used) == 3 * len(packing) and used <= graph

    # Reconstruct units using only graph edges and packing membership.
    found = [q for size, w in ((4, 1), (5, 2)) for q in cliques(graph, size)
             if len(edges(q) & used) == 3*w and
             sum(set(p) <= set(q) for p in packing) == w]
    assert len(found) == len(units) == 21 and set(found) == set(units)
    exceptional = [p for p in packing if not any(set(p) <= set(q) for q in found)]
    assert exceptional == OWNERS
    owner_edges = edge_union(exceptional)
    assert all((x, t) in used - owner_edges for o, t in zip(exceptional, tips)
               for x in o)
    triangles = cliques(graph, 3)
    outside = [p for p in triangles if not any(set(p) <= set(q) for q in found)]
    assert set(outside) == {p for p in triangles if edges(p) & owner_edges}
    assert all(len(edges(p) & owner_edges) != 2 for p in triangles)
    demands = [p for p in triangles if p not in OWNERS and edges(p) <= owner_edges]
    assert demands == [(0, 1, 2), (0, 1, 3), (0, 2, 4), (1, 5, 6), (2, 5, 7)]
    vertices = set().union(*(set(e) for e in graph))
    print(f'vertices={len(vertices)} edges={len(graph)} triangles={len(triangles)} '
          f'units={len(found)} outside={len(outside)}')

    # Check that different units intersect in edges only along label edges.
    # A triangle outside all units can touch them only on spokes.
    for u, v in combinations(found, 2):
        assert edges(u) & edges(v) == ({u[2:]} if u[2:] == v[2:] else set())
    spokes = {q[:2]: q[2:] for q in found}
    assert len(spokes) == len(found)
    assert edge_union(outside) & edge_union(found) == set(spokes)
    sets = [edges(p) for p in outside]
    counts = Counter()

    def visit(start, occupied, size):
        # One unit triangle per unused spoke and one per distinct label of
        # used spokes. These choices are compatible and attain the upper bound.
        blocked = [label for s, label in spokes.items() if s in occupied]
        total = size + len(found) - len(blocked) + len(set(blocked))
        counts[total] += 1
        for i in range(start, len(sets)):
            if not sets[i] & occupied:
                visit(i + 1, occupied | sets[i], size + 1)

    visit(0, frozenset(), 0)
    assert max(counts) == len(packing) == 28
    print(f'outside packings={sum(counts.values())} maximum={max(counts)}')

    def surviving(marks):
        assert len(marks) == len(OWNERS)
        assert all(x in o and (x, t) in spokes
                   for x, o, t in zip(marks, OWNERS, tips))
        prescribed = edge_union([set(o) - {x} for o, x in zip(OWNERS, marks)])
        return [p for p in demands if not edges(p) & prescribed]

    residual = surviving(MARKS)
    assert residual == demands[1:] and len(edge_union(residual)) == 12
    assert not surviving(OTHER)
    print(f'fixed b={len(residual)} other b=0')


if __name__ == '__main__':
    check()
