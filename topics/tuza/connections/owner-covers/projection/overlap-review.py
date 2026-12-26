"""Independent replay for Theorem 12 using the actual triangles of one array.

Use Python 3.10+ with assertions enabled. No imports from other checkers.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations


def edges(vertices):
    return frozenset(frozenset(pair) for pair in combinations(vertices, 2))


def physical_graph():
    cells = list(permutations(range(4), 2))
    row_pairs = list(combinations(range(4), 2))
    squares = [edges([v for v in cells if v[0] in pair and v[1] not in pair])
               for pair in row_pairs]
    graph = frozenset().union(*squares)
    triangles = [edges(t) for t in combinations(cells, 3) if edges(t) <= graph]
    assert len(graph) == 36 and len(triangles) == 32
    columns = [edges([v for v in cells if v[1] == k]) for k in range(4)]
    rows = [edges([v for v in cells if v[0] == k]) for k in range(4)]
    # Test the two-column replacement on every choice of column pair.
    for i, j in row_pairs:
        removed = columns[i] | columns[j] | frozenset().union(
            *(rows[k] for k in range(4) if k not in (i, j)))
        assert len(removed) == 12
        kept = frozenset().union(*rows, *columns) - removed
        assert sum(any(t <= q and t.isdisjoint(kept) for t in triangles)
                   for q in squares) == 5

    # The twelve column positions come in consecutive pairs, one per square.
    positions = [next(iter(q & col)) for q in squares for col in columns if q & col]
    assert len(positions) == len(set(positions)) == 12
    assert all(set(positions[2*i:2*i+2]) <= q for i, q in enumerate(squares))
    return triangles, positions


def local_gains():
    triangles, positions = physical_graph()
    # Make a vertex for every triangle and an edge for every shared edge.
    # A legal packing is an independent set among the unblocked triangles.
    conflict = [sum(1 << j for j, other in enumerate(triangles) if t & other)
                for t in triangles]  # includes the triangle itself
    forbid = [sum(1 << j for j, t in enumerate(triangles) if p in t)
              for p in positions]

    @cache
    def pack(allowed):
        if not allowed:
            return 0
        first = allowed & -allowed
        return max(pack(allowed - first),
                   1 + pack(allowed & ~conflict[first.bit_length() - 1]))

    for mask in range(4096):
        allowed = (1 << 32) - 1
        for j in range(12):
            if mask & (1 << j):
                allowed &= ~forbid[j]
        yield mask, pack(allowed) - 6


TABLE = (
    ("1510/177147", "0"),
    ("1870/19683", "3950/59049"),
    ("1154/6561", "1285/6561"),
    ("188/729", "269/729"),
    ("1/3", "28/81"),
    ("13/32", "1/3"),
    ("181/384", "1/3"),
)


def replay():
    gains = list(local_gains())
    cases = fixed_patterns = 0
    target = Fraction(4, 3)
    for d, expected in enumerate(TABLE):
        means, minima = [], []
        for shared in combinations(range(6), d):
            shared_mask = sum(3 << (2*i) for i in shared)
            mass, value = Counter(), Counter()
            total = 0
            # Directly sum over complete masks. Group them by their restriction
            # to the shared squares to obtain every conditional expectation.
            for mask, gain in gains:
                fixed = mask & shared_mask
                if fixed & (fixed >> 1) & 0x555:
                    continue  # both positions of a shared square are occupied
                cases += 1
                ordinary = mask ^ fixed
                weight = 2**(12 - 2*d - ordinary.bit_count())
                mass[fixed] += weight
                value[fixed] += gain * weight
                total += gain * weight * 2**(d - fixed.bit_count())
            normal = 3**(12 - 2*d)
            assert len(mass) == 3**d and set(mass.values()) == {normal}
            assert sum(2**(d - key.bit_count()) for key in mass) == 4**d
            fixed_patterns += len(mass)
            means.append(Fraction(total, normal * 4**d))
            minima.append(Fraction(min(value.values()), normal))
        surplus = min(means) - target
        cost = max(Fraction(0), target - min(minima))
        assert (surplus, cost) == tuple(map(Fraction, expected))
        margin = surplus - Fraction(6 - d, 6) * cost
        assert margin >= 0
        print(d, "sets", len(means), "A", surplus, "B", cost, "margin", margin)
    assert (cases, fixed_patterns) == (7**6, 4**6)
    print(cases, "complete cases,", fixed_patterns, "fixed patterns")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    replay()
