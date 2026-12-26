"""Independent local tests for strictness at an endpoint equality. Python 3.10+."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product


def edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def clique(vertices):
    return set(combinations(sorted(vertices), 2))


def endpoints(edges):
    return {x for e in edges for x in e}


def subsets(s):
    for size in range(len(s) + 1):
        yield from map(set, combinations(sorted(s), size))


def adjacency(edges, a):
    return {y if x == a else x for x, y in edges if a == x or a == y}


def triangle(a, b, c):
    tr = clique([a, b, c])
    assert len(tr) == 3
    return tr


def disjoint(*sets):
    return sum(map(len, sets)) == len(set.union(*sets))


class Exact:
    """Packing and covering on the actual set of triangles, including any extra ones."""
    def __init__(self, graph):
        self.graph = graph
        self.vertices = endpoints(graph)
        self.neighbors = {a: adjacency(graph, a) for a in self.vertices}
        self.triangles = [triangle(*t) for t in combinations(sorted(self.vertices), 3)
                          if triangle(*t) <= graph]
        self.full = (1 << len(self.triangles)) - 1
        self.hits = {e: sum(1 << i for i, t in enumerate(self.triangles) if e in t)
                     for e in graph}
        self.blocked = [self.removed(t) for t in self.triangles]

        @lru_cache(None)
        def pack(mask):
            if not mask:
                return 0
            i = (mask & -mask).bit_length() - 1
            # Either skip the first triangle or take it, excluding every conflict.
            return max(pack(mask ^ (1 << i)), 1 + pack(mask & ~self.blocked[i]))

        @lru_cache(None)
        def cover(mask):
            if not mask:
                return 0
            i = (mask & -mask).bit_length() - 1
            return 1 + min(cover(mask & ~self.hits[e]) for e in self.triangles[i])

        self.pack = pack
        self.cover = cover
        self.nu = pack(self.full)
        self.tau = cover(self.full)

    def removed(self, edges):
        mask = 0
        for e in edges:
            mask |= self.hits[e]
        return mask

    def avoid(self, edges):
        return self.pack(self.full & ~self.removed(edges)) == self.nu

    def pay(self, edges):
        return self.cover(self.full & ~self.removed(edges)) + len(edges) == self.tau

    def price_options(self, a, b):
        tips = sorted(self.neighbors[a] & self.neighbors[b])
        return any(self.pay({edge(y, p) for p, y in zip(tips, chosen)})
                   for chosen in product((a, b), repeat=len(tips)))


def shapes():
    yield "wheel", {edge(i, (i + 1) % 5) for i in range(5)} | {(i, 5) for i in range(5)}, []
    yield "missing", clique(range(5)) - {(0, 1)}, []
    # Up to relabeling, the nonempty intersecting edge families have these forms.
    families = [[(0, 1)], [(0, 1), (0, 2)], [(0, 1), (0, 2), (0, 3)],
                [(0, 1), (0, 2), (1, 2)]]
    for n, family in [(4, f) for f in families] + [(5, families[0])]:
        for sizes in combinations_with_replacement((4, 5), len(family)):
            graph = clique(range(n))
            nxt = n
            attached = []
            for (a, b), k in zip(family, sizes):
                private = list(range(nxt, nxt + k - 2))
                attached.append((a, b, private))
                graph |= clique([a, b] + private)
                nxt += k - 2
            kind = "pair" if n == 4 and sizes == (4,) else "attached"
            yield kind, graph, attached


def check_shapes():
    counts = Counter()
    # A degree-three private vertex can gain both missing edges even if
    # the center already belongs to the core. This only tests the degree
    # inference. In this example any cover must meet the matched set.
    base = clique(range(4)) | clique([0, 1, 4, 5]) | clique([0, 2, 6, 7])
    X = {4, 5, 6, 7}
    restored = base | {(4, 6), (5, 7)} | {(3, x) for x in X}
    assert all(len(adjacency(base, x)) == 3 for x in X)
    assert all(len(adjacency(restored, x)) >= 5 for x in range(8))
    assert adjacency(base, 3) and clique(X) & base
    for kind, graph, attached in shapes():
        oracle = Exact(graph)
        V, N = oracle.vertices, oracle.neighbors
        if len(attached) == 3 and len(endpoints([(a, b) for a, b, _ in attached])) == 3:
            # The attachment triangle already covers all four central faces.
            assert oracle.tau == 2 * oracle.nu - 2
            counts["excluded attachment triangles"] += 1
            continue
        assert oracle.tau == 2 * oracle.nu - 1
        assert all(oracle.avoid({e}) for e in graph)
        assert all(N[x] & N[y] for x, y in clique(V) - graph)
        counts["shapes"] += 1
        # For each fixed possible internal endpoint, enumerate every independent
        # set of candidate tips. Check the marks to be ruled out can all be paid.
        if kind == "wheel":
            forbidden = {(i, 5) for i in range(5)}
            assert all(oracle.pay({e}) for e in graph)
            assert all(oracle.pay({e, f}) for e, f in combinations(forbidden, 2))
        elif kind == "missing":
            forbidden = graph
        else:
            forbidden = {tuple(private) for _, _, private in attached if len(private) == 2}
        for x in V:
            for tips in subsets(N[x]):
                if clique(tips) & graph:
                    continue
                assert oracle.pay(forbidden & {edge(x, p) for p in tips})
                counts["independent tip sets"] += 1
        # Incompatibility graph of the surviving distinct marks.
        degree = Counter()
        for e, f in combinations(graph - forbidden, 2):
            counts["mark pairs"] += 1
            if not oracle.avoid({e, f}):
                degree.update([e, f])
                counts["incompatible pairs"] += 1
        assert max(degree.values(), default=0) <= 1
        # The simultaneous avoidances of section 2. Here i=x', j=z'.
        # The wheel and missing-edge shapes use separate payments.
        for d in V:
            for i, j in product(N[d], repeat=2):
                if i == j:
                    continue
                for p in N[j] - N[d] - {d}:
                    if kind in ("wheel", "missing"):
                        payable = N[j] - N[d] - {d}
                        if kind == "wheel" and j == 5:
                            continue  # all spokes excluded by independent tips above
                        assert oracle.pay({edge(j, t) for t in payable})
                    else:
                        assert oracle.avoid({edge(i, d), edge(j, p)})
                    counts["ordered active cases"] += 1
        # Final obstruction. Test all nonedges of all attached shapes.
        if attached:
            for x, y in clique(V) - graph:
                assert oracle.price_options(x, y) == (kind != "pair")
                counts["internal nonedges priced"] += 1
        # Check the remaining cases with a possibly internal center v.
        # We relax matching existence to even |X|, except that every endpoint
        # must have a nonneighbor in X. For the general attached shapes it
        # suffices to rule out covers avoiding X. Thus X must be independent.
        for v in V | {-1}:
            old = N.get(v, set())
            others = V - {v} - old
            for X in subsets(others):
                if not X or len(X) % 2 or any(X <= ({x} | N[x]) for x in X):
                    continue
                if kind == "attached" and clique(X) & graph:
                    continue
                # A matched endpoint always gains both its matching edge
                # and its restored spoke, even for an internal center.
                if any(len(N[x]) + 2 * (x in X) < 5
                       for x in (X if v == -1 else V - {v})):
                    continue
                # Outside center. Old spokes must avoid triangles in B.
                for Y in ([old] if v != -1 else subsets(others - X)):
                    if len(X | Y) < 5 or (v == -1 and clique(Y) & graph):
                        continue
                    if v == -1 and any(len(N[y]) + (y in Y) < 5 for y in V - X):
                        continue
                    counts["degree-feasible endpoint sets"] += 1
                    touch = {e for e in graph & clique(X | Y) if X.intersection(e)}
                    if kind == "attached":
                        assert len(endpoints(touch) - X) > len(X) // 2
                    else:
                        assert all(any(set(e).isdisjoint(C) for e in touch)
                                   for C in combinations(X | Y, len(X) // 2))
    print("Core checks", dict(counts))


def check_pages():
    counts = Counter()
    g = (0, 1)
    choices = tuple(product((0, 4, 5), repeat=2))
    for k in (1, 2, 3):
        for others in combinations_with_replacement(choices, k - 1):
            # Distinguish one free page. Other pages may be free too.
            pages = [triangle(0, 1, tip) for tip in range(2, k + 2)]
            units = []
            nxt = k + 2
            for tip, types in enumerate(others, 3):
                for base, size in enumerate(types):
                    if size:
                        units.append(clique([base, tip] + list(range(nxt, nxt + size - 2))))
                        nxt += size - 2
            graph = set().union(*pages, *units)
            Q = Exact(graph)
            F = Exact(graph - {g})
            assert Q.nu == 1 + F.nu and Q.tau == 2 * Q.nu - 1
            assert all(F.avoid(page - {g}) for page in pages)
            counts["page shapes"] += 1
            # Every non-page edge but an opposite private pair is avoidable
            # simultaneously with the sides of any chosen page.
            exceptions = set()
            for e in graph - set.union(*pages):
                for page in pages:
                    if not F.avoid((page - {g}) | {e}):
                        exceptions.add(e)
                    counts["unit-edge page tests"] += 1
            expected = {next(iter(clique(endpoints(unit) - set(side))))
                        for unit in units if len(unit) == 6
                        for side in unit & set.union(*pages)}
            assert exceptions == expected
            assert len(endpoints(exceptions)) == 2 * len(exceptions)
            assert endpoints(exceptions).isdisjoint(endpoints(set.union(*pages)))
            # Final exchange when an alternative option blocks a different page.
            x, z, v, external = -1, -2, -3, -4
            N = Q.neighbors
            for d, i in product(Q.vertices, repeat=2):
                if i not in N[d] or not any(edge(i, d) in t for t in pages):
                    continue
                if k == 1:
                    pairs = [(j, external) for j in N[d] - {i}]
                else:
                    if edge(i, d) == g:
                        continue  # the proof chooses an active side
                    sides = set.union(*pages) - {g} - set().union(*units)
                    pairs = [(j, p) for j in Q.vertices for p in N[j] - N[d] - {d}
                             if edge(j, p) in sides and j != i and p != i]
                for j, p in pairs:
                    old = {edge(i, d), edge(j, p)}
                    if all(old & page for page in pages):
                        assert edge(i, j) in graph
                        if k > 1:
                            assert edge(i, j) == g
                        assert F.avoid((old | {edge(i, j)}) & F.graph)
                        assert disjoint(triangle(x, i, d), triangle(z, j, p),
                                        triangle(v, x, z), triangle(v, i, j))
                        counts["four-triangle exchanges"] += 1
    print("Page checks", dict(counts))


def check_exchanges():
    counts = Counter()
    # In a book link, collapse the tips outside {i,j} to one representative.
    # A clique contains at most one tip. Only z and the four matching
    # endpoints can newly expose an edge when we restore the removed edges.
    z, y, w, i, j, t = range(6)
    link = {y, w, i, j, t}
    book = clique(link | {z}) - clique({i, j, t})
    removed = {edge(y, i), edge(w, j)} | {edge(z, a) for a in (y, w, i, j)}
    for size in (4, 5):
        for A in subsets(link):
            if len(A) > size or not clique(A) <= book - removed:
                continue
            O = set(range(6, 6 + size - len(A)))
            U = A | O
            outer = {y, w, i, j} - U
            choices = [None] + sorted(O)
            for meeting in product(choices, repeat=len(outer)):
                extra = {edge(x, o) for x, o in zip(sorted(outer), meeting)
                         if o is not None}
                old = (book - removed) | clique(U) | extra
                if any(len(adjacency(old, x) & U) > 1 for x in (outer | {z, t}) - U):
                    continue
                exposed = {edge(a, b) for a, b in clique(U)
                           if any(triangle(a, b, x) <= old | removed
                                  for x in outer | {z})}
                assert len(exposed) <= 3
                counts["book intersections"] += 1
    # The four possible supplier states at each vertex are no exposure
    # and one exposure toward any of the other three vertices.
    U = set(range(4))
    v = 10
    for supply in product(*([None] + sorted(U - {u}) for u in sorted(U))):
        contacts = {edge(u, p) for u, p in enumerate(supply) if p is not None}
        left = clique(U) - contacts
        if len(endpoints(left)) != 2 * len(left):
            continue
        assert set(supply) == U and len(left) == 2
        assert all(supply[supply[x]] != x for x in U)
        packed = [triangle(x, x + 4, p) for x, p in enumerate(supply)]
        packed += [triangle(v, x, y) for x, y in left]
        assert disjoint(*packed)
        counts["directed cycle trades"] += 1
    # Clean tips for the three selected positions in a five-clique.
    # The tips are arbitrary outside the unit, possibly the same vertex
    # and possibly one of the three matching mates.
    U = set(range(5))
    for tips in product(*(sorted(set(range(5, 11)) - {x + 5}) for x in range(3))):
        v = 11
        options = [triangle(x, x + 5, p) for x, p in enumerate(tips)]
        conflicts = set()
        for x, y in combinations(range(3), 2):
            z = 3 - x - y
            if options[x].isdisjoint(options[y]):
                assert disjoint(options[x], options[y], triangle(v, x, y),
                                triangle(v, z, z + 5))
            else:
                conflicts.add((x, y))
                assert tips[x] == y + 5 and tips[y] == x + 5
                assert disjoint(triangle(x, x + 5, y), options[z],
                                triangle(v, x, z), triangle(v, y, y + 5))
                counts["three-position conflict trades"] += 1
        assert len(conflicts) <= 1
        counts["three-position tip assignments"] += 1
    print("Exchange checks", dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_shapes()
    check_pages()
    check_exchanges()
    print("PASS")
