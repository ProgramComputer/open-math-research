"""Local checks for the link and exposure reductions. Python 3.9+, no packages."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product


def edge(i, j):
    return (i, j) if i < j else (j, i)


def clique(vertices):
    return set(combinations(sorted(vertices), 2))


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


def subsets(vertices):
    for r in range(len(vertices) + 1):
        yield from combinations(vertices, r)


def memberships(solutions, edges):
    """Per edge, encode all optimal solutions using it by their indices."""
    return {e: sum(1 << i for i, solution in enumerate(solutions)
                   if solution & bit) for e, bit in edges.items()}


def optimal_disjoint(items):
    """Maximum-weight disjoint subfamilies, recording their union of edges."""
    @lru_cache(None)
    def solve(i, allowed):
        if i == len(items):
            return 0, {0}
        mask, weight = items[i]
        best, winners = solve(i + 1, allowed)
        if allowed & mask == mask:
            val, rest = solve(i + 1, allowed ^ mask)
            if val + weight >= best:
                if val + weight > best:
                    winners = set()
                best, winners = val + weight, winners | {x | mask for x in rest}
        return best, winners

    union = 0
    for item, _ in items:
        union |= item
    result = solve(0, union)
    solve.cache_clear()
    return result


def minimum_hitting(sets):
    """Branch on which edge of one unhit triangle is paid."""
    @lru_cache(None)
    def solve(remaining):
        if not remaining:
            return 0, {0}
        best, winners = len(sets) + 1, set()
        for bit in bits(remaining[0]):
            val, rest = solve(tuple(t for t in remaining if not bit & t))
            if val + 1 < best:
                best, winners = val + 1, set()
            if val + 1 == best:
                winners.update(bit | x for x in rest)
        return best, winners

    result = solve(tuple(sets))
    solve.cache_clear()
    return result


class Shape:
    def __init__(self, edges):
        self.E = edges
        self.V = sorted({v for e in edges for v in e})
        self.id = {e: 1 << i for i, e in enumerate(sorted(edges))}
        self.faces = [v for v in combinations(self.V, 3) if clique(v) <= edges]
        faces = [self.mask(clique(t)) for t in self.faces]
        self.nu, packings = optimal_disjoint([(t, 1) for t in faces])
        self.tau, covers = minimum_hitting(faces)
        units = [(self.mask(clique(U)), size - 3)
                 for size in (4, 5) for U in combinations(self.V, size)
                 if clique(U) <= edges]
        self.rank, self.collections = optimal_disjoint(units)
        self.P = memberships(packings, self.id)
        self.C = memberships(covers, self.id)
        self.all_p = (1 << len(packings)) - 1
        self.all_c = (1 << len(covers)) - 1
        self.unpaid = {e for e in self.E if not self.C[e]}

    def mask(self, edges):
        return sum(self.id[e] for e in edges)

    def avoid(self, edges):
        possible = self.all_p
        for e in edges:
            possible &= ~self.P.get(e, 0)
        return bool(possible)

    def pay(self, edges):
        possible = self.all_c
        for e in edges:
            possible &= self.C[e]
        return bool(possible)


def attached(order, sizes):
    edges, n = clique(range(order)), order
    for i, size in enumerate(sizes, 1):
        edges |= clique([0, i, *range(n, n + size - 2)])
        n += size - 2
    return Shape(edges)


def wheel():
    return Shape({edge(i, (i + 1) % 5) for i in range(5)}
                 | {(i, 5) for i in range(5)})


def check_shapes():
    counts = Counter()
    for n in (4, 5):
        Q = Shape(clique(range(n)))
        for S in subsets(sorted(Q.E)):
            if n == 4:
                expected = any(all(i in e for e in S) for i in Q.V)
            else:
                # A maximum packing leaves a 4-cycle on four of the vertices.
                expected = any(set(S) <= clique(U) - {e, f}
                               for U in combinations(Q.V, 4)
                               for e, f in combinations(clique(U), 2)
                               if not set(e) & set(f))
            assert Q.avoid(S) == expected
            if len(S) <= 2 and (n == 5 or len(S) < 2 or not set.intersection(*map(set, S))):
                assert Q.pay(S)
            counts['clique subsets'] += 1

    for n, k in [(4, 1), (4, 2), (4, 3), (5, 1), (5, 0)]:
        for sizes in product((4, 5), repeat=k):
            Q = attached(n, sizes) if k else Shape(clique(range(5)) - {(0, 1)})
            counts['shapes'] += 1
            assert Q.tau == 2 * Q.nu - 1 and Q.rank == Q.nu - 1
            assert all(Q.avoid([e]) for e in Q.E)
            # For every possible retained set S consisting of unpayable edges,
            # test whether it meets all collections of maximum clique rank.
            for S in subsets(sorted(Q.unpaid)):
                counts['unpayable subsets'] += 1
                if all(Q.mask(S) & z for z in Q.collections):
                    assert n == 4 and sizes == (4,) and len(S) >= 2
                    assert all(not set(e).isdisjoint((0, 1)) for e in S)
                    assert any(set(e) & {2, 3} for e in S)
                    assert any(set(e) & {4, 5} for e in S)
                    counts['rank obstructions'] += 1
            check_link(Q, k == 0, counts)
            check_paths(Q, counts)
    print('Cliques, attachments and missing-edge shape', dict(counts))


def check_link(Q, missing, counts):
    # -1 and -2 model vertices off this component. A mark off the
    # component has no effect on its packings. Include placements that
    # may not come from an actual exceptional graph.
    V = Q.V
    for a, b in combinations(V + [-1], 2):
        ab = edge(a, b)
        if ab in Q.E or (missing and ab == (0, 1)):
            continue
        for p in V + [-2]:
            if p not in (a, b):
                assert Q.avoid([edge(a, p), edge(b, p)])
                counts['empty second matching on shape'] += 1

    # For each possible supported edge f of the second matching, test
    # every first-matching edge touching it and every tip.
    safe = set()
    for f in Q.E:
        ok = True
        for a, c in [f, f[::-1]]:
            for b in V + [-1]:
                if b in f or edge(a, b) in Q.E or edge(c, b) in Q.E:
                    continue
                for p in V + [-2]:
                    if p in (*f, b):
                        continue
                    ok &= Q.avoid([f, edge(a, p), edge(b, p)])
                    counts['nonempty second matching tests'] += 1
        if ok:
            safe.add(f)
    # Search all minimum covers independently. Any one remaining star
    # suffices, provided every one of its edges has passed the last test.
    for A in subsets(V):
        H = clique(A) & Q.E
        if any(clique(t) <= H for t in combinations(A, 3)):
            continue
        counts['triangle-free projections'] += 1
        assert Q.pay(H) or (not missing and any(
            Q.pay(H - {e for e in H & safe if a in e}) for a in A))


def check_paths(Q, counts):
    # These shapes have diameter at most two. A further edge in B on
    # their vertices would belong to their triangle component as well.
    W = set(Q.V)
    assert all(edge(a, b) in Q.E or any(
        edge(a, u) in Q.E and edge(b, u) in Q.E for u in W)
        for a, b in combinations(W, 2))
    # None contains an induced 4-cycle.
    for T in combinations(W, 4):
        H = clique(T) & Q.E
        assert len(H) != 4 or any(sum(v in e for e in H) != 2 for v in T)
    # Place each vertex of an induced path on or off the support.
    # Outside vertices are distinct and may have arbitrary path edges.
    for path in product([*Q.V, None], repeat=4):
        inside = [v for v in path if v is not None]
        if len(set(inside)) < len(inside):
            continue
        if any((edge(u, v) in Q.E) != (j == i + 1)
               for i, j in combinations(range(4), 2)
               for u, v in [(path[i], path[j])]
               if u is not None and v is not None):
            continue
        counts['path projections'] += 1
        unavailable = [u is not None and v is not None and edge(u, v) in Q.unpaid
                       for u, v in zip(path, path[1:])]
        assert not (unavailable[0] and unavailable[2])
        for i in (0, 1):
            if unavailable[i] and unavailable[i + 1]:
                counts['adjacent unavailable pairs'] += 1
                assert any(all(edge(x, z) in Q.E for z in path[i:i + 3])
                           for x in W - set(inside))


def check_wheel():
    Q = wheel()
    assert Q.nu == 2 and Q.tau == 3 and not Q.unpaid
    counts = Counter()
    check_paths(Q, counts)
    for A in subsets(Q.V):
        J = clique(A) & Q.E
        if any(clique(t) <= J for t in Q.faces):
            continue
        for N in subsets(sorted(J)):
            if len({v for e in N for v in e}) != 2 * len(N):
                continue
            counts['wheel matching projections'] += 1
            assert Q.avoid(N)
            for a in A:
                for b in (*A, -1):
                    if b == a or edge(a, b) in Q.E:
                        continue
                    possible = [p for p in Q.V if p not in A and edge(a, p) in Q.E
                                and (b == -1 or edge(b, p) in Q.E)]
                    for tips in subsets(possible):
                        if not tips or (b == -1 and clique(tips) & Q.E):
                            continue
                        counts['wheel tip families'] += 1
                        marks = [{edge(a, p), edge(b, p)} & Q.E for p in tips]
                        if any(Q.pay(choice) for choice in product(*marks)):
                            continue
                        assert b == -1 and a != 5 and len(tips) == 2
                        assert len(N) <= 1
                        if not N or a in N[0]:
                            counts['forced wheel augmentations'] += 1
                            assert not N or N == ((a, 5),)
                            assert all(Q.avoid([*N, *m]) for m in marks)
    print('Five-wheel', dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled. Run without -O.')
    check_shapes()
    check_wheel()
