"""Exact checks for the 18-vertex obstruction and the graph construction.

Use Python 3.10+ with assertions enabled. Only the standard library is needed.
"""
from collections import Counter, defaultdict
from itertools import combinations, product


def edge(x, y):
    assert x != y
    return (x, y) if x < y else (y, x)


def adjacency(edges):
    neighbors = defaultdict(set)
    for u, v in edges:
        assert u < v
        neighbors[u].add(v)
        neighbors[v].add(u)
    return neighbors


def triangles(edges):
    neighbors = adjacency(edges)
    for x, y in edges:
        for z in neighbors[x] & neighbors[y]:
            if y < z:
                yield (x, y, z)


def check_coloring(edges, colors, weights, vertices, capacity, strict=False):
    assert set(colors) == set(weights) == edges
    vertex_sum = Counter()
    color_sum = Counter()
    seen = set()
    for pair in edges:
        col, amount = colors[pair], weights[pair]
        assert amount >= 0
        if strict:
            assert amount > 0
        for u in pair:
            assert (u, col) not in seen
            seen.add((u, col))
            vertex_sum[u] += amount
        color_sum[col] += amount
    assert set(vertex_sum) == vertices
    assert set(vertex_sum.values()) == {capacity}
    assert max(color_sum.values()) <= capacity
    if strict:
        assert max(color_sum.values()) < capacity
    assert next(triangles(edges), None) is None
    return color_sum


def small_example():
    palette = {(16, 17): 8}
    for q, i in product(range(4), range(4)):
        palette[edge(4*q + i, 4*q + (i+1) % 4)] = 2*q + i % 2
    for q, i in product(range(2), range(4)):
        palette[8*q+i, 8*q+4+(0, 2, 1, 3)[i]] = 8
    weights = {e: 1 if c < 8 else 2 * int(e == (16, 17))
               for e, c in palette.items()}
    colors = check_coloring(set(palette), palette, weights, set(range(18)), 2)
    assert len(palette) == 25 and colors == Counter({i: 2 for i in range(9)})

    # Enumerate independent sets and rainbow matchings independently.
    masks = [sum(1 << v for v in e) for e in palette]
    alpha = max(s.bit_count() for s in range(1 << 18)
                if all((s & m) != m for m in masks))
    hist = Counter()

    def extend(used, start, size):
        hist[size] += 1
        for i in range(start, len(triples)):
            if not used & triples[i]:
                extend(used | triples[i], i+1, size+1)

    triples = [m | (1 << (18+c)) for m, c in zip(masks, palette.values())]
    extend(0, 0, 0)
    assert (18-alpha, max(hist)) == (11, 5)
    # The two color-8 edges 04 and 16 plus the edge 01 violate path closure.
    assert palette[0, 4] == palette[1, 6] and (0, 1) in palette and (4, 6) not in palette
    print("abstract J: n=18 m=25 vc=11 rho=5, rainbow counts", dict(sorted(hist.items())))


def grid_colors(d, base):
    """Greedily color H square H, with coordinate 0 or 1 recording the change."""
    palette = {}
    used = defaultdict(set)
    for (x, y), fixed in product(sorted(base), range(d)):
        for u, v, axis in [((x, fixed), (y, fixed), 0), ((fixed, x), (fixed, y), 1)]:
            assert (u, v) not in palette
            p = 0
            while p in used[u] or p in used[v]:
                p += 1
            used[u].add(p)
            used[v].add(p)
            palette[u, v] = (p, axis)
    return palette


def graph_case(base, t, cycle=False):
    nbr = adjacency(base)
    d = len(nbr)
    delta = max(map(len, nbr.values()))
    assert set(nbr) == set(range(d))
    assert next(triangles(base), None) is None and t >= 8*delta
    grid = grid_colors(d, base)
    assert len(grid) == 2*d*len(base) and max(p for p, _ in grid.values()) < 4*delta
    indices, layers = range(d), range(t)
    ncell, nglobal = d*d*t*t, 4*d*len(base)*t
    # Tuple tags are ordered a<b<c<d. Vertices are distinct across tags.
    def a(i, j, k): return (0, i, j, k)
    def b(i, j, l): return (1, i, j, l)
    def c(i, k, l): return (2, i, k, l)
    def f(j, k, l): return (3, j, k, l)

    # Build the graph and the proposed local fractional certificate.
    positive, zero, cells, weights = set(), set(), [], {}
    for i, j, k, l in product(indices, indices, layers, layers):
        A, B, C, D = a(i, j, k), b(i, j, l), c(i, k, l), f(j, k, l)
        cells.append((A, B, C, D))
        positive.update(product((A, B), (C, D)))
        zero.update(((A, B), (C, D)))
        weights[A, C, D] = weights[B, C, D] = 2*t-1
        weights[A, B, C] = 2*t+1-2*len(nbr[j])
        weights[A, B, D] = 2*t+1-2*len(nbr[i])
    assert len(positive) == 4*ncell and len(zero) == 2*ncell
    assert len(weights) == 4*ncell

    # Choose one global triangle above every grid edge.
    global_edges = set()
    packing = []
    for ((u, v), (p, axis)), h in product(grid.items(), layers):
        i, j = u
        def tip(k, l):
            return f(j, k, l) if axis == 0 else c(i, k, l)
        for vertex, k, l in [(a, h, (h+p) % t), (b, (h-p-4*delta) % t, h)]:
            e = (vertex(*u, h), vertex(*v, h))
            global_edges.add(e)
            packing.append((*e, tip(k, l)))
    assert len(global_edges) == len(packing) == nglobal
    assert not (zero & global_edges)
    zero |= global_edges
    assert not (zero & positive)
    edges = positive | zero
    assert len(adjacency(edges)) == 2*d*d*t + 2*d*t*t

    # Enumerate ALL graph triangles by common neighbors. Rebuild J from them.
    jcolors, jweights = {}, {}
    global_count = Counter()
    actual = set(triangles(edges))
    assert set(weights) <= actual
    for tri in actual:
        incident = set(combinations(tri, 2))
        marked, = incident & zero
        pair = tuple(sorted(incident & positive))
        assert len(pair) == 2 and pair not in jcolors
        jcolors[pair] = marked
        if marked in global_edges:
            assert tri not in weights
            global_count[marked] += 1
            jweights[pair] = 2
        else:
            jweights[pair] = weights[tri]
    assert len(actual) == 4*ncell + nglobal*t
    assert set(global_count) == global_edges and set(global_count.values()) == {t}
    color_totals = check_coloring(set(jcolors), jcolors, jweights, positive, 4*t, strict=True)
    assert set(color_totals) == zero
    assert sum(jweights.values()) == 4*t*(2*ncell)

    # The selected global triangles consume at most one spoke of each cell.
    used = set()
    for tri in packing:
        assert tri in actual and not used.intersection(combinations(tri, 2))
        used.update(combinations(tri, 2))
    for cell in cells:
        assert len(used.intersection(combinations(cell, 2))) <= 1
        tri = next(s for s in combinations(cell, 3) if not used.intersection(combinations(s, 2)))
        assert tri in actual
        packing.append(tri)
        used.update(combinations(tri, 2))
    assert len(used) == 3*len(packing) and len(packing) == ncell + nglobal
    assert len(zero) == 2*ncell + nglobal <= 2*len(packing)

    # Independent upper bound on alpha(J). Partition J into copies of H.
    groups = defaultdict(dict)
    witness = set()
    for spoke in positive:
        (side, i, j, _), (kind, _, k, l) = spoke
        fixed, varying = (i, j) if kind == 2 else (j, i)
        group = groups[side, kind, fixed, k, l]
        assert varying not in group
        group[varying] = spoke
        shift = side ^ (kind - 2)
        if (i+j-shift) % 5 in (0, 2):
            witness.add(spoke)
    assert len(groups) == 4*d*t*t
    for group in groups.values():
        assert set(group) == set(indices)
        assert {e for e in combinations(indices, 2)
                if edge(group[e[0]], group[e[1]]) in jcolors} == base
    print(f"G(d={d},t={t}): vertices={len(adjacency(edges))} edges={len(edges)}"
          f" triangles={len(actual)} B={len(positive)} Z={len(zero)} nu={len(packing)}")
    if cycle:
        assert base == {edge(i, (i+1) % 5) for i in range(5)}
        alpha = max(len(S) for m in range(6) for S in combinations(range(5), m)
                    if not base.intersection(combinations(S, 2)))
        assert alpha == 2
        assert len(witness) == len(groups)*alpha
        assert all(u not in witness or v not in witness for u, v in jcolors)
        vc = len(positive) - len(witness)
        assert vc == 60*t*t and vc > 2*len(packing)
        print(f"C5: alpha(J)={len(witness)} tau_B={vc} 2nu={2*len(packing)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    small_example()
    C5 = {edge(i, (i+1) % 5) for i in range(5)}
    graph_case(C5, 21, cycle=True)
    graph_case(C5 | {(0, 5)}, 24)  # nonregular check
