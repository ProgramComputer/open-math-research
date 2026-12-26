"""Independent local tests for the simultaneous switch argument. Python 3.10+."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product


def edges(vertices):
    return frozenset(frozenset(e) for e in combinations(vertices, 2))


def graph():
    # The Petersen graph as disjoint two-sets. Assign two of the later
    # gadget vertices to a leg of the first owner, one endpoint and one apex.
    vertices = [frozenset(x) for x in combinations(range(5), 2)]
    old = {frozenset((u, v)) for u, v in combinations(vertices, 2) if not u & v}
    assert len(old) == 15
    apex = {e: i for i, e in enumerate(sorted(old, key=lambda e: sorted(map(sorted, e))))}
    owners = [edges((*e, i)) for e, i in apex.items()]
    g = set(old)
    for e, i in apex.items():
        vertices.append(i)
        g.update(frozenset((i, x)) for f in old if f & e for x in f)
    packed = set.union(set(), *owners)
    triangles = {edges(t) for t in combinations(vertices, 3) if edges(t) <= g}
    assert len(packed) == 45 and len(triangles) == 75
    assert all(len(t & old) == 1 for t in triangles)
    assert not any(edges(q) <= g for q in combinations(vertices, 4))
    moves = triangles - set(owners)
    assert all(len(t & packed) == 2 for t in moves)
    assert Counter(e for t in moves for e in t & old) == Counter({e: 4 for e in old})
    targets = Counter(e for t in moves for e in (t & packed) - old)
    assert targets == Counter({e: 2 for e in packed - old})
    anchors = [e for t in moves for e in t - packed]
    assert len(set(anchors)) == 60

    # Glue the six cliques of the ordered example and an ordinary book here.
    a, _ = sorted(next(iter(apex)), key=sorted)
    names = dict(a=a, b=0)

    def part(s):
        return edges(names.get(x, x) for x in s)

    leg = next(iter(part("ab")))
    assert leg in targets
    extra = ["aij", "bik", "jtp", "kup", "atm", "buo", "aAB"]
    cliques = ["jtpq", "kupq", "atmn", "buol", "aijt", "biku"]
    added = set.union(set(), *map(part, cliques + ["aAB", "aAC", "aAD"]))
    assert not added & g
    g.update(added)
    packed.update(*map(part, extra))
    assert len(packed) == 66
    vs = set.union(set(), *g)
    faces = {edges(t) for t in combinations(vs, 3) if edges(t) <= g}
    fours = {edges(t) for t in combinations(vs, 4) if edges(t) <= g}
    assert fours == set(map(part, cliques))
    assert all(len(x & y) <= 1 for x, y in combinations(fours, 2))
    assert {q for q in fours if len(q & packed) == 3} == set(map(part, cliques[:4]))
    residual = g - set.union(set(), *owners, *map(part, ("aij", "bik", "aAB")))
    assert not any(len(f & residual) == 2 and f & targets.keys() for f in faces)
    for own, tip, pos in [("aij", "t", "ai"), ("bik", "u", "bi")]:
        spokes = part(own + tip) - part(own)
        assert spokes <= residual and len(spokes & packed) == 2
        assert part(own[2] + tip) <= packed
        assert part(pos) <= part("abi")
    assert [f for f in faces if not f & old and f & targets.keys()] == [part("abi")]
    remaining = tuple(f for f in faces if not f & (old | part("aA")))
    assert len(remaining) == 25
    # Count the book at aA separately. It has no edge in the remaining faces.
    assert len(faces) == 75 + 3 + 25
    assert not any(f & part("aAB") for f in remaining)

    @cache
    def pack(fs):
        if not fs:
            return 0
        return max(pack(fs[1:]), 1 + pack(tuple(t for t in fs if not t & fs[0])))

    @cache
    def cover(fs):
        if not fs:
            return 0
        return 1 + min(cover(tuple(t for t in fs if e not in t)) for e in fs[0])

    # A cover must also hit the 16 mutually disjoint owner faces outside
    # this calculation. Only one edge of one such face is present here.
    assert pack(remaining) == 6
    tau = 16 + cover(tuple(f for f in remaining if leg not in f))
    assert 16 + cover(remaining) == tau < 44 - 15 + 0.5
    print("Petersen owners 15 routes", len(moves), "mixed triangles", len(faces),
          "k 22 h 1 tau", tau)


def fractional():
    # Three labeled rows, seven targets up to permutation. Give each row of
    # size m the weight 1/(m-1) per occurrence. Scale all weights by 12.
    tested = inputs = 0
    for columns in combinations_with_replacement(range(1, 8), 7):
        rows = [{j for j, c in enumerate(columns) if c & (1 << i)} for i in range(3)]
        if any(len(row) not in (3, 4, 5) for row in rows):
            continue
        if any(sum(12 // (len(row) - 1) for row in rows if j in row) > 12
               for j in range(7)):
            continue
        inputs += 1
        for n in range(4):
            for forbidden in map(set, combinations(range(7), n)):
                if any(len(row & forbidden) > 1 for row in rows):
                    continue
                for i, row in enumerate(rows):
                    for j in row - forbidden:
                        reduced = [r - forbidden for r in rows]
                        reduced[i].remove(j)
                        assert any(len(set(s)) == 3 for s in product(*reduced))
                        tested += 1
    print("weighted systems", inputs, "loss tests", tested)


def blocks():
    # Each integer denotes a physical edge. 0..5 are owner legs paired in
    # order, 6..8 shared unused targets, and 9..19 private unused anchors.
    # Use the union of all avoidable request triples over final packings.
    triples = list(combinations(range(20), 3))
    full = (1 << len(triples)) - 1
    miss = [sum(1 << i for i, t in enumerate(triples) if e not in t) for e in range(20)]
    first = [(0, 1), (6, 9), (7, 10), (8, 11)]
    systems = 0
    for x, y in product(combinations((0, 1, 4, 5, 6, 7, 8), 4),
                        combinations((0, 1, 2, 3, 6, 7, 8), 4)):
        if len(set(x + y)) < 5:
            continue
        systems += 1
        second = [(2, 3), *zip(x, range(12, 16))]
        third = [(4, 5), *zip(y, range(16, 20))]
        success = 0
        for a, b, c in product(first, second, third):
            if len(set(a + b + c)) == 6:
                choices = full
                for edge in a + b + c:
                    choices &= miss[edge]
                success |= choices
        assert success == full
    print("block systems", systems, "requests per system", len(triples))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    graph()
    fractional()
    blocks()
