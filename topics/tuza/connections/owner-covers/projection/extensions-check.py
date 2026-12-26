"""Independent checks for the sealed-square extensions, Theorems 8–10.

Python 3.10 or later, standard library. No imports from the original checkers.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product


def check_deletion():
    # Check a linear identity on unit vectors in the free variables.
    for i in range(9):
        b, c, z, w, h, m, e, lam, alpha = (int(i == j) for j in range(9))
        u, p = b - 4*c, 6*c - z + w
        lhs = 45*(2*b - 3*p)
        rhs = (
            210*(b - p - c - h - alpha)
            + 30*(7*alpha - 4*u + e + lam)
            + 6*(e - 5*lam)
            + 36*(2*p - 6*c - m - e)
            + 9*(4*m - 4*c + 7*h + z)
            + 12*(11*h - z)
            + 15*h + 3*w
        )
        assert lhs == rhs
    print("Deletion identity passed on all 9 basis vectors")


def independence(neighbors):
    """Return an exact maximum independent set size function for induced subsets."""
    @cache
    def size(mask):
        if not mask:
            return 0
        # Branch on the first remaining vertex, taking it or leaving it out.
        first = mask & -mask
        rest = mask ^ first
        return max(size(rest), 1 + size(rest & ~neighbors[first.bit_length() - 1]))
    return size


# Direct transcription of Dvořák–Lidický, STACS 2017, Fig. 1(e)–(g).
# Letter pairs denote edges. Unmarked crossings have no vertex.
PIECES = {
    "triangle": "AB BC CA",
    # (e), right to left. In the last two, the top tips are A,E.
    "e-right": "AB AC BD CE CF DE DF EF",
    "e-middle": "AB AC BC BD CD AE EF EG FG FH GH DI HI",
    "e-left": "AB AC BC BD CD AE EF EG FG FH GH DI HJ IK IL JK JL KL",
    # (f), A and B are the top and bottom vertices. E,H are the inner pair.
    "f-left": "AC AF BD BG CD CE DE FG FH GH EH AI BI",
    "f-right": "AC AF BD BG CD CE DE FG FH GH EH AI BJ IK IL JK JL KL",
    # (g), top row ABCD, middle EFGH, bottom IJKL, each left to right.
    "g": "AI AE IE DH DL LH AB CD EF GH IJ KL BC BG FC FK JG JK",
}


def check_pieces():
    deletions = 0
    for label, drawing in PIECES.items():
        edges = drawing.split()
        names = sorted(set("".join(edges)))
        n = len(names)
        bit = {v: 1 << i for i, v in enumerate(names)}
        assert n % 3 == 0 and len(set(map(frozenset, edges))) == len(edges)
        sides = [0] * n
        for a, b in edges:
            assert a != b
            sides[names.index(a)] |= bit[b]
            sides[names.index(b)] |= bit[a]
        assert all(d.bit_count() in (2, 3) for d in sides)
        full = (1 << n) - 1
        high = sum(1 << i for i, d in enumerate(sides) if d.bit_count() == 3)
        alpha = independence(sides)
        assert alpha(full) == n // 3
        if n != 3:
            assert n - high.bit_count() <= 2 and alpha(high) == n // 3
        for a, b in edges:
            reduced = sides.copy()
            reduced[names.index(a)] ^= bit[b]
            reduced[names.index(b)] ^= bit[a]
            assert independence(reduced)(full) == n // 3 + 1
            deletions += 1
        print(label, "alpha", alpha(full), "degree-3 alpha", alpha(high),
              "deletions", len(edges))
    print("Passed", deletions, "edge deletions")


def pairs(vertices):
    return frozenset(map(frozenset, combinations(vertices, 2)))


def check_array():
    # Use the graph with a vertex in each off-diagonal cell. Build the six
    # four-cliques, then identify all triangles directly from the edge set.
    indices = set(range(4))
    cells = [(a, b) for a, b in product(range(4), repeat=2) if a != b]
    squares = [pairs([v for v in cells if v[0] in rows and v[1] not in rows])
               for rows in pairs(indices)]
    graph = frozenset().union(*squares)
    assert len(graph) == 36
    rows = [pairs([v for v in cells if v[0] == i]) for i in range(4)]
    columns = [pairs([v for v in cells if v[1] == i]) for i in range(4)]
    all_triangles = {pairs(triple) for triple in combinations(cells, 3)
                     if pairs(triple) <= graph}
    faces = [[t for t in all_triangles if t <= square] for square in squares]
    assert all(len(part) == 4 for part in faces)
    triangles = rows + columns + sum(faces, [])
    assert set(triangles) == all_triangles and len(all_triangles) == 32

    # Two triangles conflict exactly when they use a common physical edge.
    neighbors = [sum(1 << j for j, other in enumerate(triangles)
                     if i != j and t & other)
                 for i, t in enumerate(triangles)]
    packing = independence(neighbors)
    positions = [edge for c in columns for edge in c]
    assert len(set(positions)) == 12
    blocked = [sum(1 << j for j, t in enumerate(triangles) if edge in t)
               for edge in positions]
    full = (1 << len(triangles)) - 1
    values, cases, numerator = [], 0, 0
    for mask in range(1 << 12):
        free = full
        occupied = set()
        for i, edge in enumerate(positions):
            if mask & (1 << i):
                occupied.add(edge)
                free &= ~blocked[i]
        gain = packing(free) - 6
        numerator += gain * 2**(12 - len(occupied))
        values.append(gain)
        for i in range(12):
            if mask & (1 << i):
                assert values[mask ^ (1 << i)] >= gain

        if len(occupied) > 2 or any(len(occupied & q) > 1 for q in squares):
            continue
        # Test every permitted choice of a column in the proof of Theorem 10.
        choices = 0
        for col in columns:
            if occupied & col:
                continue
            opposed = [q for q in squares if q & col and q & occupied]
            if len(opposed) > 1:
                continue
            choices += 1
            if opposed:
                row_sets = [[r for r in rows if r & opposed[0]]]
                assert len(row_sets[0]) == 2
            else:
                row_sets = [[r] for r in rows]
            for selected in row_sets:
                used = occupied.union(col, *selected)
                assert len(used) == len(occupied) + 3*(1 + len(selected))
                available = sum(any(not (t & used) for t in part) for part in faces)
                assert available + len(selected) + 1 == 8
        assert choices and gain >= 2
        cases += 1
    expectation = Fraction(numerator, 3**12)
    assert expectation - Fraction(4, 3) == Fraction(1510, 177147)
    assert cases == 73
    print("Array gains for 4096 masks", sorted(Counter(values).items()))
    print("Expected gain", expectation, "final column cases", cases)


def check_bits():
    square = range(4)
    diagonals = {frozenset((0, 2)), frozenset((1, 3))}
    sides = pairs(square) - diagonals
    missed = Counter()
    for bits in product(range(2), repeat=4):
        bought = {e for e in sides if len({bits[i] for i in e}) == 1}
        missed[sum(not (pairs(t) & bought) for t in combinations(square, 3))] += 1
    assert missed == {0: 6, 1: 8, 4: 2}
    print("Missed faces", sorted(missed.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_deletion()
    check_pieces()
    check_array()
    check_bits()
