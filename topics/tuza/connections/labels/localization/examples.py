"""Check the three alternatives in localization.md. Python 3.10+."""
from functools import lru_cache
from itertools import combinations

V = tuple(f'v{i}' for i in range(3))
X = tuple(f'x{i}' for i in range(3))
T = tuple(f't{i}' for i in range(3))


def edge(a, b):
    return tuple(sorted((a, b)))


def edges(vertices):
    return frozenset(combinations(sorted(vertices), 2))


def packing_number(triangles):
    # Maximum independent set of the intersection graph on triangle edge sets.
    n = len(triangles)
    masks = [sum(1 << j for j in range(n) if tri & triangles[j])
             for tri in triangles]

    @lru_cache(None)
    def solve(live):
        if not live:
            return 0
        i = max((i for i in range(n) if live >> i & 1),
                key=lambda i: (live & masks[i]).bit_count())
        return max(1 + solve(live & ~masks[i]), solve(live ^ (1 << i)))

    return solve((1 << n) - 1)


def cliques(graph, size):
    adjacency = {}
    for a, b in graph:
        adjacency.setdefault(a, set()).add(b)
        adjacency.setdefault(b, set()).add(a)

    def extend(prefix, rest):
        if len(prefix) == size:
            yield frozenset(prefix)
        elif len(rest) + len(prefix) >= size:
            for vertex in sorted(rest):
                yield from extend(prefix + [vertex],
                                  {b for b in rest & adjacency[vertex] if b > vertex})

    return set(extend([], set(adjacency)))


def example(case, complete=False):
    graph = set()
    packed = []
    owners = [frozenset([X[i], V[(i + 1) % 3], V[(i + 2) % 3]]) for i in range(3)]
    for i in range(3):
        graph.update(edges(owners[i] | {T[i]}))
        packed.append(owners[i])

    def add_four(spoke, a, b):
        graph.update(edges((*spoke, a, b)))
        packed.append(frozenset((*spoke, a)))

    add_four((X[0], T[0]), 'a', 'b')
    if case == 1:
        add_four((X[1], T[1]), 'a', 'b')
        add_four((V[0], T[2]), 'c', 'd')
    if case == 2:
        add_four((X[1], T[1]), 'a', 'c')
        graph.update(edges((X[2], T[2], 'a', 'b', 'c')))
        packed.append(frozenset((X[2], T[2], 'a')))
        packed.append(frozenset((X[2], 'b', 'c')))
    if case == 3:
        add_four((X[1], T[1]), 'c', 'd')
        add_four((V[0], T[2]), 'a', 'b')
        add_four((V[1], T[2]), 'c', 'd')

    if complete:
        for i in range(3):
            for u in sorted(owners[i]):
                if not any({T[i], u} <= tri for tri in packed):
                    add_four((T[i], u), f'alpha{i}{u}', f'beta{i}{u}')

    used = frozenset().union(*(edges(tri) for tri in packed))
    assert len(used) == 3 * len(packed) and used <= graph
    triangles = cliques(graph, 3)
    assert len(packed) == packing_number([edges(tri) for tri in sorted(map(sorted, triangles))])

    # Recover the units independently from the definition.
    units = {u for size, w in ((4, 1), (5, 2)) for u in cliques(graph, size)
             if len(edges(u) & used) == 3 * w and sum(t <= u for t in packed) == w}
    exceptional = [tri for tri in packed if all(not tri <= u for u in units)]
    assert exceptional == owners
    residual = graph - set().union(*(edges(tri) for tri in exceptional))
    assert all(all(edge(tip, v) in residual for v in owner)
               for tip, owner in zip(T, owners))
    demands = {tri for tri in triangles if sum(bool(edges(tri) & edges(o)) for o in owners) >= 2}
    assert demands == {frozenset(V)}

    def label(s):
        if s not in used:
            return None
        u, = (u for u in units if s in edges(u))
        if len(u) == 4:
            opposite, = edges(u - set(s))
            if any(opposite in edges(y) for y in units - {u}):
                return opposite
        return None

    private = [edge(X[i], T[i]) for i in range(3)]
    signatures = [label(s) for s in private]
    counts = [sum(label(edge(v, T[i])) is not None for v in owners[i]) for i in range(3)]
    assert counts == ([1, 1, 2] if case == 3 else [1, 1, 0])
    assert signatures == [edge('a', 'b'), edge('a' if case != 3 else 'c', 'bcd'[case-1]), None]
    if case == 2:
        u, = (u for u in units if len(u) == 5)
        assert {e for e in edges(u) - used if not set(e) & set(private[2])} == set(signatures[:2])
    if case == 3:
        assert [label(edge(T[2], V[i])) for i in (0, 1)] == signatures[:2]
    if complete:
        assert all(edge(T[i], v) in used for i in range(3) for v in owners[i])
    else:
        assert sum(s in used for s in private) == (3 if case == 2 else 2)

    print(f'case {case}, all spokes packed={complete}, maximum={len(packed)}, '
          f'triangles={len(triangles)}, labeled counts={counts}, labels={signatures}')


if __name__ == '__main__':
    for complete in (False, True):
        for case in (1, 2, 3):
            example(case, complete)
