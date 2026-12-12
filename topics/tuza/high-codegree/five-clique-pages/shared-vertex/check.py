"""One-center obstruction for two five-cliques meeting at their root."""

from collections import Counter
from functools import cache
from itertools import combinations

ROOT = 9
LINK = (
    set(combinations(range(4), 2))
    | set(combinations(range(4, 8), 2))
    | {(2, 6), (0, 8), (1, 8), (4, 8), (5, 8)}
)
RIMS = sorted(LINK)


def subedges(vs):
    return set(combinations(sorted(vs), 2))


def completion():
    inc = [[10 + i for i, e in enumerate(RIMS) if v in e] for v in range(9)]
    edges = LINK | {(v, ROOT) for v in range(9)}
    for v, ns in enumerate(inc):
        edges.update((v, w) for w in ns)
        edges.update(subedges(ns))
    return edges, inc


def check_ambient(edges, inc):
    n = 10 + len(LINK)
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    assert adj[ROOT] == set(range(9))
    assert {e for e in edges if e[1] < 9} == LINK
    tris = [t for t in combinations(range(n), 3) if subedges(t) <= edges]
    fours = [t for t in combinations(range(n), 4) if subedges(t) <= edges]
    fives = [frozenset(t) for t in combinations(range(n), 5) if subedges(t) <= edges]
    assert all(len(a & b) <= 1 for a, b in combinations(fives, 2))
    degree = [len(v) for v in adj]
    book = [len(adj[a] & adj[b]) for a, b in edges]
    common = [len(adj[a] & adj[b] & adj[c]) for a, b, c in tris]
    four_counts = Counter(e for four in fours for e in subedges(four))
    assert max(degree) <= 11 and min(book) >= 2 and max(book) <= 5
    assert max(common) <= 3 and max(four_counts.values()) <= 5
    print(
        "Ambient vertices and edges",
        n,
        len(edges),
        "degrees",
        min(degree),
        max(degree),
        "book counts",
        min(book),
        max(book),
    )
    print(
        "Maximum four-cliques per edge",
        max(four_counts.values()),
        "maximum common neighbors per triangle",
        max(common),
        "number of five-cliques",
        len(fives),
    )
    # A distinct shadow triangle on every rim. Their edge sets are disjoint.
    shadows = [(u, v, 10 + i) for i, (u, v) in enumerate(RIMS)]
    insurance = set()
    for t in shadows:
        assert t in tris and not insurance & subedges(t)
        insurance.update(subedges(t))
    # An explicit global packing and cover for Tuza's inequality.
    packing = shadows + [tuple(ns[:3]) for ns in inc]
    used = set()
    for t in packing:
        assert t in tris and used.isdisjoint(subedges(t))
        used.update(subedges(t))
    cover = {e for e in edges if e[0] % 2 == e[1] % 2}
    assert all(cover & subedges(t) for t in tris)
    assert len(cover) <= 2 * len(packing)
    print("Global packing", len(packing), "global transversal", len(cover))


def check_packings():
    incident = [sum(1 << i for i, e in enumerate(RIMS) if v in e) for v in range(ROOT)]
    singles = [(1 << u | 1 << v, 1 << i, -1) for i, (u, v) in enumerate(RIMS)]
    for t in combinations(range(ROOT), 3):
        rim = subedges(t)
        if rim <= LINK:
            singles.append((0, sum(1 << RIMS.index(e) for e in rim), 1))

    @cache
    def vertex_cover(m):
        if not m:
            return 0
        i = (m & -m).bit_length() - 1
        u, v = RIMS[i]
        return 1 + min(vertex_cover(m & ~incident[u]), vertex_cover(m & ~incident[v]))

    result = Counter()

    def visit(i, ends, rims, charge, nonempty):
        if nonempty:
            demands = (
                sum(1 << j for j, (a, b) in enumerate(RIMS) if ends & (1 << a | 1 << b))
                & ~rims
            )
            result[charge + vertex_cover(demands)] += 1
        for j in range(i, len(singles)):
            s, r, c = singles[j]
            if not (ends & s or rims & r):
                visit(j + 1, ends | s, rims | r, charge + c, True)

    visit(0, 0, 0, 0, False)
    assert result == {1: 384, 2: 1849, 3: 2070, 4: 601, 5: 48}
    print(
        "Star triangles",
        len(singles),
        "nonempty packings",
        sum(result.values()),
        "charge frequencies",
        sorted(result.items()),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    check_ambient(*completion())
    check_packings()
