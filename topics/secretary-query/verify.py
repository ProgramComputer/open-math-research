"""Exact checks for the proposed single-query secretary rule. Python 3.9+."""
from fractions import Fraction as F
from itertools import permutations
from math import factorial

p, q = F(7, 19), F(12, 19)
target = F(9197, 25000)
six = ((48, 36, 36, 36, 36, 36), (29, 36, 36, 36, 36, 55))
eight = (57, 85, 85, 85, 85, 85, 85, 9)
assert all(sum(row) == 228 and min(row) >= 0 for row in six)
assert sum(eight) == 576 and min(eight) >= 0


def conditional_eight(order):
    """Successful ticket count. Smaller ranks are better."""
    wins = 0
    record = 9
    for item, tickets in zip(order, eight):
        if item < record:
            record = item
            accept = item
        else:
            accept = order[-1]
        if accept == 1:
            wins += tickets
    return F(wins, 576)


def conditional_six(order):
    """Worst success over all placements and sample choices below rank 8.

    If rank 8 is sampled, the interval is empty. If 8 is missed and
    rank 9 is sampled, only rank 8 can trigger the signal. If both are
    missed, any other qualifying item can only turn the signal on.
    """
    top = [item for item in order if item <= 6]
    early = int(order.index(8) < order.index(top[0]))
    j = top.index(1)
    wins = [row[j] for row in six]
    return (p * wins[0] + q * p * wins[early] + q**2 * min(wins[early:])) / 228


def baseline(n):
    return p * sum(q**k / k for k in range(1, n)) + q**n / n


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Use python3 verify.py without -O")
    low = 1
    count = 0
    for order in permutations(range(1, 9)):
        d6 = conditional_six(order) - F(1, 6)
        d8 = conditional_eight(order) - F(1, 8)
        gain = d6 + q**2 * d8
        low = min(low, gain)
        count += 1
        assert gain >= F(1, 4332), order
    assert count == factorial(8) and low == F(1, 4332)
    assert all(baseline(n) > target for n in range(1, 9))
    partial = p * sum(q**k / k for k in range(1, 23))
    assert all(baseline(n) >= partial for n in range(9, 23))
    assert partial > F(367877, 10**6)
    assert p * q**6 * low > F(5, 10**6)
    bound = partial + p * q**6 * low
    assert bound > target
    assert target * sum(F(1, factorial(j)) for j in range(9)) > 1
    print("Orders checked", count)
    print("Minimum paired gain", low)
    print("Lower bound at n >= 9", bound)
    print("Uniform guarantee above 1/e", target)
