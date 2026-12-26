"""Local tests of the Tuza core reductions. Run with Python 3.9+."""
from functools import lru_cache
from itertools import combinations


def edge(a, b):
    return tuple(sorted((a, b)))


def clique(vertices):
    return frozenset(combinations(sorted(vertices), 2))


def subsets(s):
    for k in range(len(s) + 1):
        for t in combinations(s, k):
            yield frozenset(t)


def triangles(edges):
    vertices = {v for e in edges for v in e}
    return frozenset(clique(t) for t in combinations(vertices, 3)
                     if clique(t) <= edges)


def discard(family, forbidden):
    return frozenset(t for t in family if t.isdisjoint(forbidden))


@lru_cache(None)
def packing(family):
    # Pick a triangle or leave it out.
    if not family:
        return 0
    t = next(iter(family))
    return max(1 + packing(discard(family, t)), packing(family - {t}))


@lru_cache(None)
def cover(family):
    # Hit the first remaining set in every possible way.
    if not family:
        return 0
    return 1 + min(cover(discard(family, {e})) for e in next(iter(family)))


def forms():
    # The attachments are symmetric within each listed family.
    for size, joints in [(4, [(0, 1)]), (4, [(0, 1), (0, 2)]),
                         (4, [(0, 1), (0, 2), (0, 3)]),
                         (4, [(0, 1), (0, 2), (1, 2)]), (5, [(0, 1)])]:
        for large in range(len(joints) + 1):
            units = {}
            n = size
            for i, joint in enumerate(joints):
                extra = 3 if i < large else 2
                units[joint] = clique((*joint, *range(n, n + extra)))
                n += extra
            yield range(n), clique(range(size)), units
    yield range(5), clique(range(5)) - {(0, 1)}, {}


def attachment_checks():
    shapes = excluded = links = placements = 0
    for V, D, units in forms():
        shapes += 1
        E = D.union(*units.values())
        T = triangles(E)
        h, cost = packing(T), cover(T)
        if len(units) == 3 and not set.intersection(*map(set, units)):
            # Triangle contacts cover all four central faces.
            assert cost == 2 * h - 2
            excluded += 1
            continue
        assert cost == 2 * h - 1
        # Potentially unpaid edges in each choice of preferred attachment.
        central = {f for f in D if len(D) == 6 and
                   all(len(set(f) & set(j)) == 1 for j in units)}
        allowed = [central | {f for f in U if len(U) == 6 and
                               len(set(f) & set(j)) == 1}
                   for j, U in units.items()] or [set()]
        for A in subsets(V):
            if any(clique(t) <= E for t in combinations(A, 3)):
                continue
            links += 1
            J = E & clique(A)
            # Seek a minimum cover that includes all supported link edges
            # except possibly a subset of one of the listed stars.
            for S in allowed:
                remaining = J & S
                if remaining and not set.intersection(*map(set, remaining)):
                    continue
                required = J - remaining
                if len(required) + cover(discard(T, required)) == cost:
                    break
            else:
                raise AssertionError((D, units, A))
        for f in set.union(*allowed):
            for a, c in [f, f[::-1]]:
                # The two extra labels model distinct exterior vertices.
                # Permit either mark to be absent from this component.
                for b in (*V, -1):
                    if b in f or edge(a, b) in E or edge(b, c) in E:
                        continue
                    for p in (*V, -2):
                        if p in (*f, b):
                            continue
                        placements += 1
                        forbidden = {f, edge(a, p), edge(b, p)}
                        assert packing(discard(T, forbidden)) == h, (E, f, a, b, p)
        packing.cache_clear()
        cover.cache_clear()
    print("Lemma 5: shapes, excluded, link subsets, ordered placements",
          shapes, excluded, links, placements)


def matchings(E, m):
    for edges in combinations(E, m):
        if len({v for e in edges for v in e}) == 2 * m:
            yield frozenset(edges)


def wheel_checks():
    V = set(range(6))
    E = {edge(i, (i + 1) % 5) for i in range(5)} | {(i, 5) for i in range(5)}
    T = triangles(E)
    tests = cases = 0
    for A in subsets(V):
        J = E & clique(A)
        if not J or triangles(J):
            continue
        m = max(k for k in range(1, 4) if any(matchings(J, k)))
        for N in matchings(J, m):
            tests += 1
            assert packing(discard(T, N)) == 2
            for a in A:
                for b in (A | {6}) - {a}:  # b = 6 lies outside this wheel
                    ab = edge(a, b)
                    if ab in E or triangles(J | {ab}) or any(matchings(J | {ab}, m + 1)):
                        continue
                    possible = {p for p in V - A if edge(a, p) in E and
                                (b == 6 or edge(b, p) in E)}
                    for tips in subsets(possible):
                        if not tips or (b == 6 and clique(tips) & E):
                            continue
                        cases += 1
                        marks = {frozenset(E & {edge(a, p), edge(b, p)}) for p in tips}
                        # Extra sets in the cover problem force a hit on every option.
                        assert cover(T | marks) == 3 or any(
                            packing(discard(T, N | mark)) == 2 for mark in marks
                        ), (A, N, a, b, tips)
    print("Lemma 6: wheel matchings, sets of options", tests, cases)


def odd_cycles():
    count = 0
    for m in range(2, 8):
        n = 2 * m + 1
        E = {edge(i, (i + 1) % n) for i in range(n)}
        for M in matchings(E, m):
            count += 1
            residual = E - M
            assert any(matchings(residual, m))
            covers = [set(C) for C in combinations(range(n), m)
                      if all(set(e) & set(C) for e in residual)]
            assert all(any(set(e) & C for C in covers) for e in M)
    print("Odd cycles of lengths 5 through 15: maximum matchings", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    attachment_checks()
    wheel_checks()
    odd_cycles()
