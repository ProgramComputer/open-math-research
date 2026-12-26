"""Local check of the subcubic cores in Fig. 1 of Dvorak and Lidicky (2017)."""

from itertools import combinations


def triangle(a, b, c):
    return [(a, b), (b, c), (c, a)]


def diamond(a, b, i, j):
    # a and b are the nonadjacent tips.
    return [(i, j), (a, i), (a, j), (b, i), (b, j)]


def examples():
    yield 'triangle', triangle(0, 1, 2)
    # Fig. 1(e). Replace one, two or three vertices of a triangle by diamonds.
    for k in (1, 2, 3):
        edges = []
        devices = []
        for i in range(3):
            if i < k:
                edges.extend(diamond(4*i, 4*i+1, 4*i+2, 4*i+3))
                devices.append((4*i, 4*i+1))
            else:
                devices.append((4*i, 4*i))
        for i in range(3):
            edges.append((devices[i][1], devices[(i+1) % 3][0]))
        yield f'diamond-{k}', edges
    # Fig. 1(f). Two triangles with an edge and two two-edge paths between them.
    base = triangle(0, 1, 2) + triangle(3, 4, 5)
    base += [(1, 4), (0, 6), (3, 6), (2, 7), (5, 7)]
    yield 'Havel-1', base + [(6, 8), (7, 8)]
    yield 'Havel-2', base + [(6, 8), (7, 9)] + diamond(8, 9, 10, 11)
    # Fig. 1(g). Alternating attachments from the two triangles to a six-cycle.
    edges = triangle(0, 1, 2) + triangle(3, 4, 5)
    for i in range(6):
        edges += [(6+i, 6+(i+1) % 6), (i, 6+2*(i % 3)+i//3)]
    yield 'triangle-dominated-six', edges


def check(name, edges):
    edges = [frozenset(e) for e in edges]
    vertices = sorted(set.union(*(set(e) for e in edges)))
    n = len(vertices)
    assert len(set(edges)) == len(edges) and all(len(e) == 2 for e in edges)
    deg = {v: sum(v in e for e in edges) for v in vertices}
    assert all(d in (2, 3) for d in deg.values()) and n % 3 == 0
    k = n // 3
    seen = set()
    for choice in combinations(vertices, k+1):
        inside = [e for e in edges if e.issubset(choice)]
        assert inside
        if len(inside) == 1:
            seen.add(inside[0])
    assert len(seen) == len(edges)
    flags = sum(d == 2 for d in deg.values())
    if name != 'triangle':
        assert flags <= 2
        high = [v for v in vertices if deg[v] == 3]
        assert any(not any(e.issubset(choice) for e in edges) for choice in combinations(high, k))
    print(name, n, len(edges), flags, len(seen))


if not __debug__:
    raise SystemExit('Enable Python assertions for this check.')
for label, graph in examples():
    check(label, graph)
