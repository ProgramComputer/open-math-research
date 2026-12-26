"""Checks of mixed-repair.md adapted from adaptive-check.py. Python 3.10 or later, standard library."""

from fractions import Fraction as Q
from itertools import combinations, product


def weight(i, j):
    return (Q(1) if min(i, j) == 1 else Q(4, 5)) / max(i, j)


def table():
    minimum = {}
    for i in range(1, 4):
        for j in range(i, 4):
            values = {}
            for same in range(i):
                for opposite in range(min(i - same, 2)):
                    count = i + j - 2 - same - opposite
                    total = 0
                    for bits in product(range(2), repeat=count):
                        left = 1 + sum(bits[:i - 1])
                        right = (1 + sum(bits[i - 1:]) + sum(bits[:same])
                                 + sum(1 - b for b in bits[same:same + opposite]))
                        total += weight(left, right)
                    values[same, opposite] = total / 2**count
            minimum[i, j, 0] = min(values.values())
            minimum[i, j, 1] = min(x for (_, neg), x in values.items() if not neg)
            print("degrees", i, j, "blue", minimum[i, j, 0], "red", minimum[i, j, 1])

    z = [None, Q(1, 6), Q(7, 120), Q(0)]
    for (i, j, red), value in minimum.items():
        assert value >= Q(3, 8) + z[i] + z[j] + red * Q(3, 80)
    margins = []
    for i in range(1, 4):
        incidence = i * (Q(3, 16) + z[i]) + (Q(3, 160) if i == 3 else 0)
        cost = Q(1, 2) - incidence / 4
        bound = Q(8 - i, 14)
        print("degree", i, "cost", cost, "independence coefficient", bound)
        margins.append(bound - cost)
    assert all(x > 0 for x in margins)
    assert 4 * margins[1] > Q(1, 7)
    print("difficult margin from four degree-two vertices", 4 * margins[1] - Q(1, 7))
    return minimum


def face(a, b, c):
    return frozenset(tuple(sorted(e)) for e in combinations((a, b, c), 2))


def tip_patterns():
    # Positions correspond to the sides ac,bc,ad,bd. Each has room for
    # one neighbor. Identify tips across the two lists up to renaming.
    def visit(prefix, largest):
        if len(prefix) == 4:
            yield prefix
            return
        for x in [None, *range(4, largest + 2)]:
            if len(prefix) % 2 and x is not None and prefix[-1] == x:
                continue
            yield from visit(prefix + [x], max(largest, x or 0))

    yield from visit([], 3)


def layouts(minimum):
    # Vertices a,b,c,d are 0,1,2,3. No edges besides those forced by the
    # required contacts are needed. Induced triangles must obey the color rule.
    left, right = face(0, 1, 2), face(0, 1, 3)
    sides = [(0, 2), (1, 2), (0, 3), (1, 3)]
    counts = [0, 0, 0, 0]
    discarded, all_red = 0, 0
    checked = set()
    for tips in tip_patterns():
        adjacent = [face(*e, x) for e, x in zip(sides, tips) if x is not None]
        prescribed = [left, right, *adjacent]
        graph = set().union(*prescribed)
        vertices = sorted(set().union(*graph))
        triangles = [t for p in combinations(vertices, 3) if (t := face(*p)) <= graph]
        for red_choices in product(*[sorted(t) for t in prescribed]):
            counts[0] += 1
            red = set(red_choices)
            if any(len(t & red) != 1 for t in prescribed):
                continue
            if any(len(t & red) == 2 for t in triangles):
                continue
            contacts = prescribed
            if any(f & g and g & h and h & f for f, g, h in combinations(contacts, 3)):
                continue
            neighbors = [[t for t in contacts if u != t and u & t] for u in (left, right)]
            if set().union(*neighbors) != set(prescribed):
                continue
            counts[1] += 1
            discarded += any(len(t & red) == 1 and t not in prescribed for t in triangles)
            all_red += any(t <= red for t in triangles)
            i, j = sorted(map(len, neighbors))
            key = (i, j, int((0, 1) in red))
            checked.add(key)
            hits, value = 0, Q(0)
            for bits in product(range(2), repeat=len(vertices)):
                missed = {t for t in prescribed if all(bits[a] != bits[b] for a, b in t - red)}
                if left not in missed or right not in missed:
                    continue
                hits += 1
                value += weight(*(len(missed.intersection(ns)) for ns in neighbors))
            assert 8 * hits == 2 ** len(vertices)
            assert value / hits >= minimum[key]
            counts[2] += hits
            counts[3] += (value / hits == minimum[key])
    print("local color options", counts[0], "valid", counts[1],
          "conditional bit patterns", counts[2], "attaining minimum", counts[3])
    print("with unselected contacts", discarded, "with all-red triangles", all_red)
    assert len(checked) == 12


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    layouts(table())
