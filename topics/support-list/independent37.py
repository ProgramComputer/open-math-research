"""Exhaustive six-subset check of Csóka's two lists. Python 3.8+, stdlib."""

from fractions import Fraction
from itertools import combinations
from math import comb


def strict_below(x, parity=None):
    """Match the footnote definition, including the negative odd case."""
    step = 1 if parity is None else 2
    y = max(i for i in range(-100, 101)
            if i < x and (parity is None or i % 2 == parity))
    if not (y < x <= y + step):
        raise ArithmeticError("Search did not find the strict predecessor")
    return y


def count(n, k, d, s):
    # Scale the actual allocation and threshold by the same number, 64*s.
    # Exhaust all subsets of distinct positions even when weights coincide.
    scale = d.denominator * s
    w = [scale // s] * s + [0] * (n - s)
    if min(w) < 0 or sum(w) != scale:
        raise ArithmeticError("Invalid allocation")
    threshold = scale * d
    if k != 6 or threshold.denominator != 1:
        raise ValueError("This checker specializes to six-subsets")
    limit = threshold.numerator
    wins = seen = 0
    for a, b, c, e, f, g in combinations(range(n), k):
        total = w[a] + w[b] + w[c] + w[e] + w[f] + w[g]
        if total == limit:
            raise ArithmeticError("Unexpected threshold tie")
        wins += total > limit
        seen += 1
    if seen != comb(n, k):
        raise ArithmeticError("Incomplete enumeration")
    return wins


def main():
    n, k, d = 37, 6, Fraction(11, 64)
    if not (1 <= k <= n and 0 < d < 1):
        raise ValueError("Illegal KR instance")
    raw = (1 / d, 1 / (2 * d - 1), k / d, (2 * k - n) / (2 * d - 1))
    rounded = tuple(strict_below(x, parity)
                    for x, parity in zip(raw, (None, 1, None, n % 2)))
    print("Unrounded", raw)
    print("Rounded", rounded)
    if rounded != (5, -3, 34, 37):
        raise ArithmeticError("Check rounding")
    common = set(rounded) | {5, 7, 8, 11, 14, 17, 20, 23, 26}
    # Proceedings §4 p. 139 and v3 pp. 20-21 give the same shifts.
    short = common | {n - 10, n - 7, n - 6, n - 5, n - 4, n - 3, n}
    # v2 p. 5 gives a longer list.
    long = common | {n - 24, n - 21, n - 18, n - 15, n - 13, n - 12,
                     n - 10, n - 9, n - 7, n - 6, n - 5, n - 4, n - 3, n}
    scores = {s: count(n, k, d, s) for s in range(1, n + 1)}
    print("Six-subsets per allocation", comb(n, k))
    print("Counts for sizes 1 through 37", list(scores.values()))
    if scores[29] != 1425060 or max(scores[s] for s in scores if s != 29) != 1418592:
        raise ArithmeticError("Counts disagree with certificate")
    for source, entries in [("2017 and v3", short), ("v2", long)]:
        legal = sorted(entries.intersection(scores))
        best = max(scores[s] for s in legal)
        gap = Fraction(scores[29] - best, comb(n, k))
        print(source, "legal sizes", legal)
        print("Best listed count", best, "at", [s for s in legal if scores[s] == best])
        print("Probability advantage of size 29", gap)
        if 29 in legal or gap <= 0:
            raise ArithmeticError("Disproof failed")


if __name__ == "__main__":
    main()
