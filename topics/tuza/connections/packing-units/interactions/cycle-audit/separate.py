"""One connected family of triangles beyond both pseudoforest tests."""
from itertools import combinations, product
from check import F, build, choices, clique, ends, max_packings, orient


def test():
    # Vertices 1 through 20 form the path. Vertex 0 is the apex.
    # Vertices 21 through 26 index the six row-column intersections.
    rows = [F((21, 22, 23)), F((24, 25, 26))]
    cols = [F((21 + j, 24 + j, 27 + j)) for j in range(3)]
    designated = [F((2 + 4*i, 3 + 4*i)) for i in range(5)]
    blocks = [core | pair for core, pair in zip(rows + cols, designated)]
    assert len(F().union(*blocks)) == 19
    assert all(len(q) == 5 for q in blocks)
    assert all(len(a & b) <= 1 for a, b in combinations(blocks, 2))

    fan = [clique(F((0, j, j + 1))) for j in range(1, 20)]
    graph = F().union(*fan, *map(clique, blocks))

    def cliques(size, vertices):
        return {F(v) for v in combinations(vertices, size) if clique(F(v)) <= graph}

    triangles = set(map(clique, cliques(3, range(30))))
    assert triangles == set(fan).union(*(map(clique, cliques(3, b)) for b in blocks))
    assert len(triangles) == 69
    assert all(0 not in q for q in cliques(4, range(30)))
    connected = {fan[0]}
    while (larger := {t for t in triangles if any(t & u for u in connected)}) != connected:
        connected = larger
    assert connected == triangles

    for b in blocks:
        faces = tuple(map(clique, cliques(3, b)))
        assert all(len(p) == 2 for p, _ in max_packings(faces))
        assert all(len(c) == 4 for c in choices(b))
    assert 4 * len(blocks) > len(F().union(*blocks))
    (result,) = max_packings(tuple(fan))
    owners = fan[::2]
    assert set(result[0]) == set(owners)
    assert not result[1].intersection(F().union(*map(clique, blocks)))
    assert orient(10, combinations(range(10), 2)) is None

    # Unit-cover choices only affect whether each designated edge is paid.
    options = []
    for b, edge in zip(blocks, designated):
        by_status = {edge in c: c for c in choices(b)}
        assert len(by_status) == 2
        options.append(by_status.values())
    groups = {(i, i+1): [fan[2*i+1]] for i in range(9)}
    for setting in product(*options):
        assert build(triangles, 20, owners, list(map(ends, owners)),
                     [F()]*10, [F()]*10, groups, F().union(*setting), False)
    print('30 vertices, 69 triangles in one component, 32 unit payment patterns passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    test()
