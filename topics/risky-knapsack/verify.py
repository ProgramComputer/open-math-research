"""Exact finite checks for the examples in the risky knapsack paper.

Run with Python 3.9 or later. No dependencies. These checks test the
examples only. The uniform upper bound requires the proof in the paper.
"""
from fractions import Fraction as Q
from functools import lru_cache


def items(k):
    p, q = Q(1, k), Q(k - 1, k)
    # Each item is (value, ((size, probability), ...)).
    coin = p, ((0, q), (1, p))
    unit = Q(1), ((1, Q(1)),)
    gamble = Q(k - 1), ((0, p), (2, q))
    return coin, unit, gamble


def fractional_benchmark(bag):
    """Solve the original LP by decreasing value per unit cost."""
    entries = []
    for value, law in bag:
        assert sum(prob for _, prob in law) == 1
        cost = sum(min(s, 1)*prob for s, prob in law)
        weight = value*sum(prob for s, prob in law if s <= 1)
        assert weight == cost > 0
        entries.append((weight/cost, cost))
    total, space = Q(0), Q(1)
    for density, mass in sorted(entries, reverse=True):
        take = min(space, mass)
        total += density*take
        space -= take
    return total


def trial_policy(k):
    """Insert coins until the first one, then gamble. Otherwise add the unit."""
    coin, unit, gamble = items(k)
    assert fractional_benchmark([coin]*k + [unit, gamble]) == 1

    def play(count, space, earned):
        if space == 0:
            item = gamble
        elif count == k:
            item = unit
        else:
            item = coin
        value, law = item
        result = Q(0)
        for size, prob in law:
            if size > space:  # An overflow loses all value on this branch.
                continue
            payoff = earned + value
            if item is coin:
                payoff = play(count+1, space-size, payoff)
            result += prob*payoff
        return result
    return play(0, 1, Q(0))


def identical_optimum(k, n):
    """Bellman recursion over every possible decision in the identical instance."""
    coin = items(k)[0]
    value, law = coin

    @lru_cache(None)
    def best(t, room):
        stop = t*value
        if t == n:
            return stop
        insert = sum(prob*best(t+1, room-size)
                     for size, prob in law if size <= room)
        return max(stop, insert)
    return best(0, 1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    pairs = 0
    for k in range(2, 33):
        q = Q(k - 1, k)
        assert trial_policy(k) == 1 + q**(k+1)
        for n in range(k, 4*k+1):
            assert identical_optimum(k, n) == q**(k-1) + 2*q**k - q**n
            pairs += 1
    print(f"Checked 31 sharpness examples and {pairs} identical-item optima.")
