"""Reference sampler and fixed-order policy for nonnegative rational rewards.

The duration law is never an input. The caller supplies free, compatible labels
at each slot. Labels are integer indices and smaller labels win exact ties.
"""

from fractions import Fraction
from functools import cmp_to_key
from secrets import randbelow

J = 1_999_999


def draw_level(draw=randbelow):
    """Encode discount 0 by -1, and 2**j by j, including j=0."""
    u = draw(200)
    if u < 10:
        return -1
    if u < 199:
        return 0
    j = 1
    while j < J and draw(2):
        j += 1
    return j


def priority(rewards, levels):
    """Return indices sorted by descending exact discounted score."""
    c = tuple(Fraction(x) for x in rewards)
    r = tuple(levels)
    if len(r) != len(c) or any(x < 0 for x in c):
        raise ValueError("Expected one discount per nonnegative reward")
    if any(not isinstance(j, int) or not -1 <= j <= J for j in r):
        raise ValueError("Invalid discount level")

    def before(i, j):
        # Cross-multiply input denominators first. Higher undiscounted
        # reward wins immediately if the gap exceeds its maximum discount.
        a = c[i].numerator * c[j].denominator
        b = c[j].numerator * c[i].denominator
        if a == b:
            if a and r[i] != r[j]:
                return r[i] - r[j]
            return i - j
        if a < b:
            return -before(j, i)
        # (a-b)*2**J >= a suffices since K is strictly larger than 2**J.
        if (a-b).bit_length() + J > a.bit_length():
            return -1
        x = 0 if r[i] < 0 else 1 << r[i]
        y = 0 if r[j] < 0 else 1 << r[j]
        gap = (a-b) * (100 + (1 << J)) ** 2 - a*x + b*y
        return -1 if gap > 0 else 1 if gap < 0 else i - j

    return tuple(sorted(range(len(c)), key=cmp_to_key(before)))


def random_order(rewards, draw=randbelow):
    return priority(rewards, (draw_level(draw) for _ in range(len(rewards))))


def choose(order, free_compatible):
    available = set(free_compatible)
    return next((v for v in order if v in available), None)


def check():
    # Exercise both the large-gap shortcut and the full comparison at
    # a one-unit gap on either side of a tie, using the actual J.
    for sequence, result in [([0], -1), ([9], -1), ([10], 0), ([198], 0),
                             ([199, 0], 1), ([199, 1, 0], 2), ([199, 1, 1, 0], 3)]:
        coins = iter(sequence)
        assert draw_level(lambda _: next(coins)) == result
    assert draw_level(lambda n: n - 1) == J
    assert priority([0, 0, 1, 1], [J, -1, J, 0]) == (3, 2, 0, 1)
    assert priority([Fraction(2, 7), Fraction(3, 7)], [-1, J]) == (1, 0)
    k2 = ((1 << J) + 100) ** 2
    for delta in (-1, 0, 1):
        other = k2 - (1 << J) + delta
        assert priority([k2, other], [J, -1]) == ((0, 1) if delta <= 0 else (1, 0))
        assert priority([other, k2], [-1, J]) == ((0, 1) if delta >= 0 else (1, 0))
    order = random_order([2, 1], lambda _: 0)
    assert [choose(order, menu) for menu in [{1, 0}, {1}, set(), {0}]] == [0, 1, None, 0]
    print("PASS: sampler boundaries, exact priority comparisons, eligibility and reuse")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run checks with assertions enabled")
    check()
