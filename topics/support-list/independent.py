"""Direct check of the counterexample to Csóka, arXiv:1505.06984v3, §4.

Run with Python 3.8 or later. Only standard-library modules are needed.
"""

from fractions import Fraction
from itertools import combinations
from math import ceil, comb


def predecessor(x, parity=None):
    """Largest integer strictly below x, optionally of the specified parity."""
    candidate = ceil(x) - 1
    if parity is not None and candidate % 2 != parity:
        candidate -= 1
    step = 1 if parity is None else 2
    if not (candidate < x <= candidate + step):
        raise ArithmeticError("Incorrect strict predecessor")
    return candidate


def main():
    n, k, d = 22, 3, Fraction(5, 33)
    if not (1 <= k <= n and 0 < d < 1):
        raise ValueError("Illegal KR instance")

    # Read footnote 5 on p. 20 together with the displayed list on p. 21.
    rounded = (predecessor(1 / d), predecessor(1 / (2 * d - 1), 1),
               predecessor(k / d), predecessor((2 * k - n) / (2 * d - 1), n % 2))
    listed = set(rounded) | {5, 7, 8, 11, 14, 17, 20, 23, 26,
                             n - 10, n - 7, n - 6, n - 5, n - 4, n - 3, n}

    # Problem 4.1 chooses unordered subsets of distinct indices. Sum their
    # allocations directly, with no formula for the number of successes.
    samples = tuple(combinations(range(n), k))
    if len(samples) != comb(n, k):
        raise ArithmeticError("Sample space size mismatch")
    scores = {}
    for s in range(1, n + 1):
        weights = [Fraction(1, s)] * s + [Fraction(0)] * (n - s)
        if min(weights) < 0 or sum(weights) != 1:
            raise ArithmeticError("Infeasible allocation")
        totals = [sum(weights[i] for i in sample) for sample in samples]
        if d in totals:
            raise ArithmeticError("Unexpected threshold tie")
        scores[s] = sum(total > d for total in totals)

    legal = sorted(listed.intersection(scores))
    best_listed = max(scores[s] for s in legal)
    best_uniform = [s for s in scores if scores[s] == max(scores.values())]
    print("Rounded entries", rounded)
    print("Legal entries", legal)
    print("Success counts for sizes 1 through 22", list(scores.values()))
    print("Maximum listed count", best_listed, "of", len(samples))
    print("Best uniform support sizes", best_uniform)
    if (rounded != (6, -3, 19, 22) or 13 in legal or best_uniform != [13]
            or scores[13] != 988 or best_listed != 980
            or max(scores[s] for s in range(7, 13)) != 880
            or max(scores[s] for s in range(14, 20)) != 969):
        raise ArithmeticError("Disagreement with the proposed certificate")
    print("Probability advantage over the list",
          Fraction(scores[13] - best_listed, len(samples)))


if __name__ == "__main__":
    main()
