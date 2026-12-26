"""Independent finite tests for the two endpoint arguments. Python 3.9+."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product


def pairs(V):
    return frozenset(combinations(sorted(V), 2))


def vertices(E):
    return {v for e in E for v in e}


def degree(E, v):
    return sum(v in e for e in E)


def powerset(V):
    for r in range(len(V)+1):
        for C in combinations(V, r):
            yield frozenset(C)


def triangles(E):
    return [pairs(t) for t in combinations(vertices(E), 3) if pairs(t) <= E]


def matchings(E):
    yield frozenset()
    for e in E:
        for M in matchings([d for d in E if d > e and set(d).isdisjoint(e)]):
            yield M | {e}


@lru_cache(None)
def beta(E):
    """Every vertex cover includes an endpoint of the chosen edge."""
    if not E:
        return 0
    return 1 + min(beta(frozenset(d for d in E if v not in d))
                   for v in next(iter(E)))


def examples():
    # A Petersen graph (adjacency is disjointness of two-element sets)
    # joined by one bridge to a square, with or without the diagonal ac.
    labels = list(combinations(range(5), 2))
    H = {(i, j) for i, j in pairs(range(10))
         if set(labels[i]).isdisjoint(labels[j])}
    a, b, c, d = range(10, 14)
    M0 = {(a, b), (c, d)}
    for diagonal in (False, True):
        J = H | M0 | {(0, a), (b, c), (a, d)}
        if diagonal:
            J.add((a, c))
        assert len(triangles(J)) == 2 * diagonal
        assert not triangles(J - M0)
        counts = Counter()
        for M in matchings(J):
            if not M:
                continue
            counts['nonempty'] += 1
            X = vertices(M)
            rem = frozenset(J - M)
            local = frozenset(e for e in rem if not X.isdisjoint(e))
            cost = beta(local)
            assert cost >= len(M)
            assert beta(rem) > len(M)
            if len(M) == 7:
                counts['maximum'] += 1
                assert cost > len(M)
            if cost == len(M):
                counts['equality'] += 1
                assert M in (M0, {(a, d), (b, c)})
                assert not triangles(rem)
                assert beta(rem) == 8
        assert counts['maximum'] and counts['equality'] == 2
        print('Petersen and square, diagonal', diagonal, dict(counts))
        beta.cache_clear()


def cone_links(n, m):
    """Generate link graphs with prescribed matching M, triangle-free
    remainder B in the cone, and each link edge on a link triangle.
    B triangle-free requires that the unmatched vertices be independent.
    For any two matching blocks, a link edge across them must complete
    a triangle with a matching edge in one of those blocks. Thus every
    selected cross edge has another selected edge sharing one endpoint
    in the same rectangle. This works also for one unmatched singleton.
    """
    blocks = [(2*i, 2*i+1) for i in range(m)] + [(i,) for i in range(2*m, n)]
    M = set(blocks[:m])
    options = []
    for R, S in combinations(blocks, 2):
        rectangle = list(product(R, S))
        options.append([F for F in powerset(rectangle)
                        if all(any(e != f and not set(e).isdisjoint(f) for f in F)
                               for e in F)])
    adj = [set() for _ in range(n)]

    def add(i, K):
        if i == len(options):
            if all(adj[x] & adj[y] for x, y in M) and all(
                    len(adj[v]) + (v < 2*m) >= 2 for v in range(n)):
                yield frozenset(M | K)
            return
        for F in options[i]:
            # A triangle added now has two edges in earlier rectangles,
            # as each block is independent in the matching-deleted graph.
            if any(adj[x] & adj[y] for x, y in F):
                continue
            for x, y in F:
                adj[x].add(y)
                adj[y].add(x)
            yield from add(i+1, K | F)
            for x, y in F:
                adj[x].remove(y)
                adj[y].remove(x)

    return add(0, frozenset())


def packing_at_least(faces, k):
    if k == 0:
        return True
    for i, T in enumerate(faces):
        if len(faces) - i < k:
            break
        if packing_at_least([U for U in faces[i+1:] if T.isdisjoint(U)], k-1):
            return True
    return False


def cone_checks():
    counts = Counter()
    for n in range(4, 9):
        for m in range(1, n//2+1):
            M = {(2*i, 2*i+1) for i in range(m)}
            for J in cone_links(n, m):
                counts['links'] += 1
                W = J | {(i, n) for i in range(n)}
                faces = triangles(W)
                mult = Counter(e for T in faces for e in T)
                assert all(mult[e] >= 2 for e in W)
                if any(sum(mult[e] == 2 for e in T) > 1 for T in faces):
                    # Every triangle at the apex belongs to a four-clique,
                    # because every link edge belongs to a link triangle.
                    continue
                counts['multiplicity tests passed'] += 1
                if packing_at_least(faces, m+1):
                    continue
                counts['no augmentation'] += 1
                assert n == 2*m
                assert all(degree(J, v) == 3 for v in range(n))
                assert all(not pairs({v} | {u for e in J if v in e for u in e}) - J
                           for v in range(n))
                assert not triangles(W - M - {(i, n) for i in range(2*m)})
    print('Cones, link orders 4 to 8', dict(counts))


def lost_vertices():
    # In the link at z, y is the cone vertex and w the partner of z.
    # The matching on Z has been relabeled in consecutive pairs.
    counts = Counter()
    for k in range(3, 8):
        Z, w, y = set(range(k)), k, k+1
        for r in range(k//2 + 1):
            I = {(2*i, 2*i+1) for i in range(r)}
            for neighbors in powerset(Z):
                E = I | {(x, w) for x in neighbors} | {(x, y) for x in Z | {w}}
                counts['links'] += 1
                d = {v: degree(E, v) for v in Z | {y, w}}
                if min(d.values()) < 2 or any(d[a] == d[b] == 2 for a, b in E):
                    continue
                # Here each edge joining two degree-two vertices would
                # give two incident edges at z of multiplicity two in a
                # four-clique. Test the weak bound on every matching.
                for M in matchings(E):
                    X = vertices(M)
                    if beta(frozenset(e for e in E - M if not X.isdisjoint(e))) < len(M):
                        break
                else:
                    counts['survivors'] += 1
                    if not I:
                        assert neighbors == Z
                    else:
                        assert r == 1 and k == 3 and 2 in neighbors
                        assert neighbors & {0, 1}
                        counts['singleton'] += 1
        beta.cache_clear()
    print('Links at a lost vertex, |Z| from 3 to 7', dict(counts))


def shapes():
    yield 'wheel', {(i, 5) for i in range(5)} | {
        tuple(sorted((i, (i+1) % 5))) for i in range(5)}
    yield 'missing', pairs(range(5)) - {(0, 1)}
    for size, k in [(4, 1), (4, 2), (4, 3), (5, 1)]:
        for orders in product((4, 5), repeat=k):
            E = pairs(range(size))
            n = size
            for i, q in enumerate(orders, 1):
                E |= pairs([0, i, *range(n, n+q-2)])
                n += q-2
            yield 'attached', E


def shape_checks():
    counts = Counter()
    for kind, P in shapes():
        counts['shapes'] += 1
        V = vertices(P)
        low = {v for v in V if degree(P, v) < 5}
        faces = triangles(P)
        for y in V | {-1}:  # -1 means outside triangle support
            for extra in powerset(V - low - {y}):
                A = (low - {y}) | extra
                if any(T <= pairs(A) for T in faces):
                    continue
                # If y sees a vertex outside A, that vertex cannot also
                # be adjacent to a vertex of this component of its link.
                if any(tuple(sorted((z, y))) in P and any(
                        tuple(sorted((z, u))) in P for u in A)
                        for z in V - A - {y}):
                    continue
                counts['placements'] += 1
                assert kind != 'missing'
                if kind == 'attached':
                    assert all(degree(P & pairs(A), v) <= 1 for v in A)
                    continue
                assert kind == 'wheel' and y in (-1, 5) and A == set(range(5))
                counts['wheel placements'] += 1
        if kind == 'wheel':
            rim = P & pairs(range(5))
            for R in combinations(rim, 2):
                assert packing_at_least([T for T in faces if T.isdisjoint(R)], 2)
                counts['rim pairs'] += 1
    print('Residual support', dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable the assertions.')
    examples()
    cone_checks()
    lost_vertices()
    shape_checks()
