"""Independent arithmetic for the six continuations. Run with Python 3.

This checks the finite table for all T > 4, assuming the one-test lemma.
It does not simulate a policy or verify that lemma.
"""
from fractions import Fraction


# The pairs (a,b) here are WINDOW ENDPOINTS [a*T + 1, b*T].
# The second column (u,v) places the offline initial jobs at u*T + v.
ROWS = [
    (12, (6, 0), [(0, 2), (2, 4), (4, 6)]),
    (36, (4, 0), [(0, 4), (5, 9)]),
    (20, (6, 0), [(0, 6)]),
    (36, (6, 0), [(0, 2), (2, 6)]),
    (15, (0, 1), [(1, 9)]),
    (24, (2, 0), [(0, 2), (3, 9)]),
]


def le(x, y):
    """Whether x(T) <= y(T) for every T > 4, with (a,b)(T) = a*T + b."""
    slope, intercept = y[0] - x[0], y[1] - x[1]
    return slope >= 0 and 4 * slope + intercept >= 0


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions to run this check.")
    weighted_tests = weighted_rows = weighted_lengths = 0
    costs = [0] * 7
    for weight, (u, v), windows in ROWS:
        assert weight > 0
        weighted_rows += weight
        free_left, free_right = (u, v), (u + 1, v)
        assert le((0, 1), free_left) and le(free_right, (7, 0))
        previous_end = (0, 1)
        for a, b in windows:
            j, odd = divmod(a + b, 2)
            assert not odd and 0 <= a < j <= 7
            left, right = (a, 1), (b, 0)
            assert le(previous_end, left)
            assert le(right, free_left) or le(free_right, left)
            previous_end = right
            weighted_lengths += weight * (j - a)
            weighted_tests += weight
            costs[j - 1] += weight * (j - a)

    assert costs == [72] * 7
    assert (weighted_rows, weighted_lengths, weighted_tests) == (143, 504, 263)
    # Optimize the online upper bound on the simplex of counts divided
    # by m. Its vertices are "reject all" and "all at one target".
    online = [weighted_lengths] + [
        weighted_lengths + weighted_rows - c for c in costs
    ]
    offline = weighted_rows + 2 * weighted_lengths
    loss = 6 * weighted_tests
    assert (offline, max(online), loss) == (1151, 575, 1578)
    ratio = Fraction(offline, max(online))
    assert ratio == 2 + Fraction(1, 575) > 2 + Fraction(1, 576)
    print("PASS: six continuations, seven equal costs, ratio", ratio,
          "and weighted loss below", loss, "* m")


if __name__ == "__main__":
    main()
