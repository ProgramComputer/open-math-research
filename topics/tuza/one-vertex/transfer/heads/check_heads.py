"""Run with python3 -B check_heads.py. Uses only the standard library."""

from functools import lru_cache
from itertools import combinations


def pairs(items):
    return frozenset("".join(pair) for pair in combinations(sorted(items), 2))


def triangles(edges):
    vertices = sorted(set("".join(edges)))
    return [
        "".join(triple)
        for triple in combinations(vertices, 3)
        if pairs(triple) <= edges
    ]


def optima(edges):
    """Exact packing and covering by branching on the first remaining triangle."""
    triplets = tuple(pairs(triangle) for triangle in triangles(edges))

    @lru_cache(None)
    def pack(remaining):
        if not remaining:
            return 0
        first, *others = remaining
        skip = pack(tuple(others))
        take = 1 + pack(tuple(s for s in others if first.isdisjoint(s)))
        return max(skip, take)

    @lru_cache(None)
    def cover(remaining):
        if not remaining:
            return 0
        return 1 + min(
            cover(tuple(s for s in remaining if e not in s)) for e in remaining[0]
        )

    return len(triplets), pack(triplets), cover(triplets)


def check(name, native, ordinary, matching, free_legs="", strict=True, weak=True,
          paired=True, target=None, expected=()):
    # Lowercase names are heads, uppercase names are tips. Reserve x for spokes.
    native = native.split()
    ordinary = set(ordinary.split())
    matching = set(matching.split())
    exposed = set("".join(matching))
    assert len(exposed) == 2 * len(matching) and matching.isdisjoint(ordinary)
    assert all(label.isupper() and label[0] < label[1] and len(label) == 2
               for label in ordinary | matching)
    assert all(a < b and (a + b).islower() and r.isupper() for a, b, r in native)
    q = len(native)
    edges = frozenset().union(*(pairs(t) for t in native))
    assert len(edges) == 3 * q
    for a, r in free_legs.split():
        assert a.islower() and r.isupper() and "".join(sorted((a, r))) not in edges
        edges |= pairs((a, r))
    heads = {v for v in "".join(edges) if v.islower()}
    assert "x" not in heads
    spokes = {a + "x" for a in heads}
    F = edges | ordinary | matching
    rows = [optima(graph) for graph in (F, F - matching, F - matching | spokes, F | spokes)]
    print(name)
    print("  (triangles, packing, cover) for F, F-M, F-M+xU, F+xU", rows)
    assert [p for _, p, _ in rows[:3]] == [q] * 3
    assert tuple(rows) == expected
    head_triangles = [t for t in triangles(F) if t.islower()]
    assert "abc" in head_triangles
    ordinary_contacts = [t for t in triangles(F) if t[:2] in ordinary and t[2] in heads]
    match_contacts = [t for t in triangles(F) if t[:2] in matching and t[2] in heads]
    print("  heads", head_triangles, "ordinary", ordinary_contacts, "on M", match_contacts)
    arrows = {}
    sources = {}
    for a, b, r in native:
        active = 0
        for i, j in ((a, b), (b, a)):
            witnesses = {t[:2] for t in ordinary_contacts if t[2] == i and r in t[:2]}
            if witnesses:
                arrows[i, j] = witnesses
                sources[i, j] = r
                active += 1
        assert active <= 1 or r not in exposed
    print("  arrows", sorted((i+j, sorted(w)) for (i, j), w in arrows.items()))
    if target is not None:
        assert {i+j for (i, j) in arrows if i in "abc" and j in "abc"} == set(target.split())
    clashes, different, conflicts = [], [], []
    base = {tuple(sorted((a, b))): r for a, b, r in native}
    for (a, h), (c, d) in combinations(arrows, 2):
        if h == d and pairs((a, c)) <= F:
            clashes.append((a, c, h))
            if any(rs != pq for rs in arrows[a, h] for pq in arrows[c, d]):
                different.append((a, c, h))
        if a == c:
            r, s = sources[a, h], sources[a, d]
            if {r, s} <= exposed and "".join(sorted((r, s))) in ordinary:
                t = base.get(tuple(sorted((h, d))))
                if t and pairs((a, t)) <= F:
                    conflicts.append((a, h, d, t))
    print("  common ends", clashes, "distinct labels", different, "paired conflicts", conflicts)
    assert (not clashes) == strict and (not different) == weak and (not conflicts) == paired
    assert rows[3][2] <= 2 * q
    if name == "paired failure":
        assert "RSa" in ordinary_contacts
        assert "Tab" in triangles(F) and "Tac" in triangles(F)
        assert "aT" in free_legs.split() and "bcT" in native
    if name == "shared partner":
        assert different == [("a", "b", "d")]
        assert not free_legs and exposed == {t[2] for t in native}
        assert len(exposed) == q
        assert head_triangles == ["abc", "abd"]
        assert len(match_contacts) == len(matching) == 7
        assert len(arrows) == q
        active_legs = {sources[i,j] + i for i, j in arrows}
        inactive_legs = {sources[i,j] + j for i, j in arrows}
        matching_legs = {r + a for r1, r2, a in match_contacts for r in (r1, r2)}
        assert inactive_legs == matching_legs
        live_spokes = {t[2] + "x" for t in ordinary_contacts}
        assert len(live_spokes) == 6
        first_cover = live_spokes | active_legs | matching
        unhit = [t for t in triangles(F | spokes) if first_cover.isdisjoint(pairs(t))]
        assert unhit == head_triangles
        assert len(first_cover | {"ab"}) == 2 * q
        assert all((first_cover | {"ab"}) & pairs(t) for t in triangles(F | spokes))
        packing = match_contacts + "RSa PTb VWc AEf BJg CDh abc".split()
        assert set(packing) <= set(triangles(F)) and len(packing) == q
        assert len(frozenset().union(*(pairs(t) for t in packing))) == 3 * q
        print("  restored ab. Repaired cover size", len(first_cover) + 1,
              "comparison packing size", len(packing))


if __name__ == "__main__":
    check("two active", "abR bcP acV adS beT", "RS PT", "PR SV TU", "eU",
          target="ab bc", expected=((11, 5, 5), (8, 5, 5), (13, 5, 6), (16, 6, 7)))
    check("one label", "abR bcP acV adP ceR", "PR", "VW", "aW", strict=False,
          target="ab ba bc cb", expected=((14, 5, 5), (13, 5, 5), (18, 5, 6), (19, 6, 7)))
    check("paired failure", "abR acS bcT", "RS", "PR QS", "aT bP", paired=False,
          target="ab ac", expected=((8, 3, 4), (7, 3, 3), (10, 3, 4), (11, 4, 5)))
    check("shared partner", "abR bcP acV adS bdT ceW bfA cgB ahC ehD fyE gyF fzI gzJ",
          "RS PT VW AE EI BJ FJ CD", "ST AR BP CV DW EF IJ", strict=False, weak=False,
          target="ab bc ca", expected=((31, 14, 14), (24, 14, 14), (34, 14, 16), (41, 18, 18)))
