"""Local consistency checks for the two exposure arguments. Python 3.9+."""
from collections import Counter
from itertools import combinations, product
from functools import lru_cache


def edge(a, b):
    return tuple(sorted((a, b)))


def pairs(V):
    return frozenset(combinations(sorted(V), 2))


def subsets(V, low=0, high=None):
    for n in range(low, 1 + (len(V) if high is None else high)):
        for U in combinations(V, n):
            yield frozenset(U)


def vertices(E):
    return {v for e in E for v in e}


def matching(E):
    return len(vertices(E)) == 2*len(E)


@lru_cache(None)
def optima(U):
    """Enumerate every maximum triangle packing and minimum edge cover."""
    E = pairs(U)
    T = [pairs(t) for t in combinations(U, 3)]
    for k in range(len(E)//3, 0, -1):
        packings = set()
        for P in combinations(T, k):
            used = frozenset.union(*P)
            if len(used) == 3*k:
                packings.add(used)
        if packings:
            break
    for c in range(len(E)+1):
        covers = [C for C in subsets(E, c, c) if all(C & t for t in T)]
        if covers:
            break
    assert k == len(U)-3 and c == 2*k
    return packings, covers


def packing(*faces):
    return len(set.union(set(), *(pairs(f) for f in faces))) == 3*len(faces)


def clique_tests():
    count = Counter()
    for n in (4, 5):
        U = frozenset(range(n))
        packings, covers = optima(U)
        for S in subsets(pairs(U), 0, 2):
            if n == 5 or len(S) < 2 or not matching(S):
                assert any(not P & S for P in packings)
                count['packing choices'] += 1
            if n == 5 or len(S) < 2:
                assert any(S <= C for C in covers)
                count['cover choices'] += 1

    Q = frozenset(range(5))
    D = pairs([0, 1, 2]) | pairs([0, 3, 4])
    C = pairs([0, 3, 4]) | {(1, 2)}
    assert C in optima(Q)[1]
    for E in subsets(pairs(Q) - {(0, 1), (0, 2)}):
        if not any(E <= cov for cov in optima(Q)[1]):
            assert E - D
            count['exposure sets needing a cross edge'] += 1
    # N is the set of neighbors in Q of one external vertex.
    for N in subsets(Q):
        if 0 in N and N & {1, 2}:
            continue
        count['exterior neighborhoods'] += 1
        for v in N:
            if sum(v in e for e in D & pairs(N)) >= 2:
                assert {0, 3, 4} <= N and v in {0, 3, 4}
    # The forced link in the unavoidable case.
    L = pairs('acde') | {edge('x', v) for v in 'cd'}
    M = {edge('c', 'd'), edge('a', 'e')}
    assert L - M == {edge(i, j) for i in 'cd' for j in 'aex'}
    assert all(set(e) & vertices(M) for e in L - M)
    print('Clique choices', dict(count))


def local_exposures():
    """Generate the neighborhood of Q on an arbitrary unit U in B.
    Record all old exposures first, including possible third vertices
    outside the pictured sets. No assumption about unexposed edges in
    a five-clique of W is used at this stage.
    """
    Q = frozenset(range(5))  # a,b,c,d,e
    R = pairs(Q) - pairs([0, 1, 2]) - pairs([0, 3, 4])
    counts = Counter()
    for size in (4, 5):
        for I in subsets(Q, 0, 2):
            if not pairs(I) <= R:
                continue
            U = I | set(range(5, 5 + size-len(I)))
            outside = sorted(Q - I)
            # Test all isolated units. Allow one prior exposure for
            # the stronger assertion about b and c.
            for S in subsets(pairs(U), 0, int(bool(I & {1, 2}))):
                choices = []
                for q in outside:
                    prior = frozenset(i for i in I if edge(i, q) in R)
                    choices.append([N for N in subsets(U - I)
                                    if pairs(N | prior) <= S])
                for assignment in product(*choices):
                    # No vertex off Q can see both a and either of b,c.
                    adj = dict(zip(outside, assignment))
                    adj.update({q: U - I for q in I})
                    if adj[0] & (adj[1] | adj[2]):
                        continue
                    exposures = S.union(*(pairs(I | adj[q]) for q in outside))
                    assert len(exposures) <= 2 or vertices(exposures) != U
                    counts[(size, len(S))] += 1
    print('Unit placements by order and old exposure count', dict(counts))


def supports():
    yield 'wheel', {(i, 5) for i in range(5)} | {edge(i, (i+1) % 5) for i in range(5)}
    yield 'missing', pairs(range(5)) - {(0, 1)}
    for n, k in [(4, 1), (4, 2), (4, 3), (5, 1)]:
        for orders in product((4, 5), repeat=k):
            P = pairs(range(n))
            start = n
            for i, q in enumerate(orders, 1):
                P |= pairs([0, i, *range(start, start+q-2)])
                start += q-2
            yield 'attached', P


def two_vertices():
    counts = Counter()
    for kind, P in supports():
        V = vertices(P)
        neighbors = {v: {u for u in V if edge(u, v) in P} for v in V}
        allowed = V.copy()
        for U in subsets(V, 4, 5):
            if not pairs(U) <= P:
                continue
            S = {e for e in pairs(U) if set.intersection(
                *(neighbors[u] for u in e)) - U}
            if len(S) <= 1:
                allowed -= U
        counts['shapes'] += 1
        for b, c in pairs(V) - P:
            counts['nonedges'] += 1
            if not {b, c} <= allowed:
                continue
            # Any such neighbor off Q would keep all its old neighbors
            # and have degree at least five on the support. Within Q
            # the only possible neighbors in B are d,e.
            low = {v for v in neighbors[b] | neighbors[c] if len(neighbors[v]) < 5}
            assert len(low) >= 3
            counts[kind] += 1
    print('Nonadjacent pair tests', dict(counts))


def classified_units():
    """A matched x in the unit can have a mate seeing at most one
    other vertex of that unit in B. Record this vertex or None.
    The graph of edges not exposed in W must be a matching.
    """
    counts = Counter()
    for n in (4, 5):
        U = frozenset(range(n))
        for t in range(n+1):
            A = frozenset(range(t))
            for unmatched in subsets(A, 0, 1):
                X = sorted(A - unmatched)
                for targets in product(*[[None, *sorted(U-{x})] for x in X]):
                    counts['placements'] += 1
                    sources = {x: p for x, p in zip(X, targets) if p is not None}
                    supplied = {edge(x, p) for x, p in sources.items()}
                    if not matching(pairs(U) - pairs(A) - supplied):
                        continue
                    assert t >= n-1
                    if t < n:
                        active = {x for x in sources if sources[x] not in A}
                        assert len(active) >= t-1
                        for unpaid in subsets(A, 0, 1):
                            assert active - unpaid and len(A - unpaid) >= 2
                        counts['one vertex outside link'] += 1
                    elif n == 4:
                        # Here U plus the link center is a five-clique.
                        if not matching(pairs(U) - supplied):
                            continue
                        assert len(supplied) == 4 and set(sources.values()) == U
                        a = 0
                        b = sources[a]
                        c = sources[b]
                        d = sources[c]
                        assert {a, b, c, d} == U and sources[d] == a
                        opposite = pairs(U) - supplied
                        faces = [(x, 10+x, p) for x, p in sources.items()]
                        faces.extend((9, a, b) for a, b in opposite)
                        assert packing(*faces)
                        assert matching({edge(10+x, p) for x, p in sources.items()})
                        counts['cycle exchanges'] += 1
                    else:
                        counts['five inside link'] += 1
    print('Classified units', dict(counts))


def exchanges():
    counts = Counter()
    # A unit U with a single vertex d off the link. The active mate
    # X of x lies in a second unit V that meets U at d. For an option
    # at z with tip p outside U, the old edge zp prevents p in V.
    for q, r in product((4, 5), repeat=2):
        U = frozenset(range(q))
        d, v, X, p = 0, 9, 10, 20
        V = frozenset([d, *range(X, X+r-1)])
        for x, z in product(U - {d}, repeat=2):
            if x == z:
                continue
            assert any(not P & {edge(x, d), edge(x, z)} for P in optima(U)[0])
            assert any(edge(X, d) not in P for P in optima(V)[0])
            assert packing((x, X, d), (v, x, z))
            counts['unmatched replacements'] += 1
            # A mate of z may be in V or outside it.
            for Z in [*sorted(V-{d, X}), 21]:
                assert packing((x, X, d), (z, Z, p), (v, x, z))
                assert not ({edge(z, p), edge(Z, p)} & (pairs(U) | pairs(V)))
                counts['outside-tip replacements'] += 1
            for tip in U - {z}:
                assert any(edge(z, tip) in C for C in optima(U)[1])
                assert any(edge(X, d) in C for C in optima(V)[1])
                counts['two simultaneous payments'] += 1
    # For three free options in the last five-clique, a tip cannot be
    # inside U. It can be another chosen mate or a further vertex, with
    # repetitions permitted among the latter.
    for tips in product(*[(set(range(3, 9)) - {i+3}) for i in range(3)]):
        T = [(x, x+3, tips[x]) for x in range(3)]
        assert any(packing(T[x], T[y], (9, x, y)) for x, y in pairs(range(3)))
        counts['triples of free tips'] += 1
    print('Local exchanges', dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable the assertions.')
    clique_tests()
    local_exposures()
    two_vertices()
    classified_units()
    exchanges()
