"""Independent checks for the exterior packing argument, Python 3.10+.

Use python3 -B square-audit.py with assertions enabled. No input files.
The global graph arguments, including the matching construction, are on paper.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations


def square():
    # Sides indexed cyclically. Opposite pairs are 0101 and 1010.
    pairs = (5, 10)
    faces = [3, 6, 12, 9]  # only the sides of each face
    for used in range(16):
        available = any(not (used & f) for f in faces)
        assert available == all((used & r) != r for r in pairs)
    for marked in (0, *pairs, 15):
        cost = 0
        for initial in pairs:
            bought = initial | marked
            assert all(f & bought for f in faces)
            cost += bought.bit_count() - 2
        assert cost == marked.bit_count()  # two orientations, two sides per mark
    print("PASS square occupancy and orientation costs")


def exceptional():
    # Six bits for a K4's links. A member survives when all its bits are clear.
    links = tuple(combinations(range(4), 2))
    rows = [sum(1 << i for i, e in enumerate(links) if v in e) for v in range(4)]

    def remaining(mask):
        return sum((mask & row) == 0 for row in rows)

    counts = Counter()
    for used in range(64):
        if not remaining(used):
            continue
        marked = used
        for i in range(6):
            if not remaining(used | (1 << i)):
                marked |= 1 << i
        # A 1 means the initial orientation bought the component's resource.
        # Charge both sides of any missing mark, then one per still missed member.
        charges = [2 * (marked & ~initial).bit_count() + remaining(marked | initial)
                   for initial in range(64)]
        j, expected = used.bit_count(), F(sum(charges), 64)
        counts[j] += 1
        assert expected == (F(1, 2), 2, 5, 6)[j]
        assert 4 * expected <= 2 + 9 * j
    assert counts == {0: 1, 1: 6, 2: 12, 3: 4}
    print("PASS admissible states by occupied links:", dict(sorted(counts.items())))


def identities():
    # These expressions are homogeneous linear forms. Unit-vector tests
    # compare all coefficients, with no bound on the graph parameters.
    for k in range(7):
        b, p, c, a, r, h, w = [int(i == k) for i in range(7)]
        x = b - p - c
        u = b - 4*c
        cost16 = 32*p + 8*c + 48*a + 108*r
        assert 32*b - cost16 == (108*(x-a-r) + 20*(3*a-u)
                                 + 20*(3*x-u) + 8*(17*p-12*b))
        z = 6*c - p + w  # squares with two exceptional resources
        g = 3*(x-h) - u
        assert 12*b - 17*p == 6*g + w + (11*h-z) + 7*h
    for i in range(1, 7):
        for j in range(1, 7):
            for parallel in range(1, min(i, j) + 1):
                assert i + j - parallel <= 11
    for red in range(4):
        for blue in range(4 - red):
            assert min(red, blue) <= 1
    print("PASS both linear identities and local degree bounds")


def finite_check():
    # Reproduce the submitted finite range by eliminating p. At fixed b,c
    # and maximal r=x-a the cost increases with x (slope 19/4). The lower
    # endpoint of x comes from 3x>=u and the upper from 17p>=12b.
    cases = 0
    for b in range(1001):
        for c in range(b // 4 + 1):
            u = b - 4*c
            a = (u + 2) // 3
            xmax = (5*b)//17 - c
            if a > xmax:
                continue
            cases += xmax - a + 1
            assert 19*xmax <= 6*c + 15*a
    print("PASS arithmetic through b=1000,", cases, "feasible triples (b,p,c)")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    square()
    exceptional()
    identities()
    finite_check()
