"""Generate the graph from its owners and page tips. Python 3.10+, standard library."""
from functools import lru_cache
from itertools import combinations


def edge(i, j):
    assert i != j
    return tuple(sorted((i, j)))


def boundary(vertices):
    return frozenset(edge(i, j) for i, j in combinations(vertices, 2))


def build(r):
    v = [f"v{i}" for i in range(r + 1)]
    t = [f"t{i}" for i in range(r + 1)]
    owners = [(u, "z", w, "x") for u, w in zip(v, t)]
    owners.extend([(v[-1], v[0], "a", "b"), (v[-1], "x", "b", t[-1])])
    packed, pages, legs, bases = [], [], set(), set()
    for p, q, w, u in owners:
        packed.append(boundary([p, q, w]))
        pages.append(boundary([q, w, u]))
        bases.add(edge(q, w))
        legs.update([edge(p, q), edge(p, w)])
    assert len(legs | bases) == 3 * (r + 3)
    graph = frozenset.union(*packed, *pages) | {edge(i, j) for i, j in zip(v, v[1:])}
    vertices = set().union(*graph)
    triangles = {face for tri in combinations(vertices, 3)
                 if (face := boundary(tri)) <= graph}
    assert len(triangles) == 3 * r + 12
    assert {f for f in triangles if len(f & (legs | bases)) == 1} == set(pages)
    assert all(len(p & bases) == 1 for p in pages)
    remaining = {f & legs for f in triangles if not f & bases}
    spine = [edge(i, "z") for i in v] + [edge(v[-1], j) for j in ("x", t[-1], "b", v[0])]
    leaf = edge(v[-1], "a")
    pairs = {frozenset(p) for p in zip(spine, spine[1:])}
    pairs.add(frozenset([leaf, spine[-2]]))
    assert remaining == pairs | {frozenset([spine[0], spine[r], spine[-1]])}
    return graph, triangles, spine, leaf, legs, remaining


def packing(triangles):
    # Branch on the use of the first triangle, retaining only compatible choices.
    faces = sorted(triangles, key=lambda t: sorted(t))
    conflicts = [sum(1 << i for i, f in enumerate(faces) if f & g) for g in faces]

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 0
        i = mask.bit_length() - 1
        return max(solve(mask ^ (1 << i)), 1 + solve(mask & ~conflicts[i]))

    return solve((1 << len(faces)) - 1)


def check(r):
    graph, triangles, spine, leaf, legs, demands = build(r)
    n = len(spine)
    half = (n - 1) // 2

    def covers(choice):
        return all(choice & d for d in demands)

    assert covers(set(spine[1::2]) | {spine[0]})
    votes = {g: 0 for g in legs}
    for offset in range(n):
        picked = {spine[(i + offset) % n] for i in [0, *range(1, n, 2)]}
        if spine[-2] not in picked:
            picked.add(leaf)
        assert covers(picked)
        for g in picked:
            votes[g] += 1
    assert all(votes[e] == half + 1 for e in spine)
    assert votes[leaf] == half and max(votes.values()) == half + 1
    if r == 4:
        assert packing(triangles) == 7
        ordered = sorted(legs)
        total, best, least_spine = 0, n, n
        for bits in range(1 << len(legs)):
            picked = {g for i, g in enumerate(ordered) if bits >> i & 1}
            if covers(picked):
                total += 1
                best = min(best, len(picked))
                least_spine = min(least_spine, len(picked & set(spine)))
        assert best == least_spine == 5
        print("r=4 packing 7 leg masks", 1 << len(legs), "covers", total,
              "least total and spine", best, least_spine)
    print("r", r, "edges", len(graph), "triangles", len(triangles),
          "maximum marginal", f"{half+1}/{n}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for r in range(4, 22, 2):
        check(r)
