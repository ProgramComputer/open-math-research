"""Independent exact reconstruction of the six-state homogeneous bandit.

Run with Python 3.10 or later, e.g.  python3 reproduce.py
No external dependencies. The enumeration is finite and is not a Lean proof.
Rewards use eighths. A two-letter row lists equiprobable destinations.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb

STATES = "ABDWGH"
TABLE = {
    "A": (("AB", 8), ("DD", 0)),
    "B": (("DD", 0), ("AB", 8)),
    "D": (("DD", 0), ("DD", 8)),
    "W": (("GH", 7), ("AB", 8)),
    "G": (("AB", 8), ("WW", 7)),
    "H": (("WW", 7), ("AB", 8)),
}


def advance(passive, active):
    """Successor row multiplicities, reward in eighths, and twice mean counts."""
    rows = dict.fromkeys(["AB", "DD", "WW", "GH"], 0)
    reward8 = 0
    for a, counts in enumerate((passive, active)):
        for state, count in zip(STATES, counts):
            destinations, payoff = TABLE[state][a]
            rows[destinations] += count
            reward8 += payoff * count
    mean2 = tuple(sum(n * pair.count(y) for pair, n in rows.items()) for y in STATES)
    return tuple(rows[pair] for pair in ("AB", "DD", "WW", "GH")), reward8, mean2


def word_counts(start, word):
    """Count all 2^k fair-bit strings, including those on deterministic rows."""
    ans = dict.fromkeys(STATES, 0)
    for bits in product(range(2), repeat=len(word)):
        state = start
        for action, bit in zip(word, bits):
            state = TABLE[state][action][0][bit]
        ans[state] += 1
    return tuple(ans.values())


def verify_model():
    assert set(STATES) == TABLE.keys()
    for state in STATES:
        assert len(TABLE[state]) == 2
        for row, reward8 in TABLE[state]:
            assert len(row) == 2 and set(row) <= set(STATES) and 0 <= reward8 <= 8
        assert max(pay for row, pay in TABLE[state]) == 8
    overlaps = {}
    for w in product(range(2), repeat=4):
        for i, j in product(STATES, repeat=2):
            p = word_counts(i, w)
            r = word_counts(j, (0,) * 4)
            assert sum(p) == sum(r) == 16
            overlaps[i, j, w] = Fraction(sum(map(min, p, r)), 16)
    key = ("G", "D", (1, 0, 0, 0))
    assert min(overlaps.values()) == overlaps[key] == Fraction(1, 4)
    print(f"Overlap: {len(overlaps)} pairs and words, minimum 1/4 attained at {key}")

    # Counts out of two arms represent the fluid masses after division by two.
    # Both the first step and the stationary step reach the same distribution.
    for passive, active in (("G", "W"), ("A", "B")):
        counts = [tuple(int(s == i) for s in STATES) for i in (passive, active)]
        rows, gain8, mean2 = advance(*counts)
        assert rows == (2, 0, 0, 0) and mean2 == (2, 2, 0, 0, 0, 0)
        assert gain8 == 16 and sum(counts[1]) == 1
    assert all(TABLE[s][1 - a][1] < 8 for s, a in (("G", 0), ("W", 1)))
    print("Unit reward: static certificate and first step pass, unique maximizing W,G actions")

    error = Fraction(2, 128) + 4 / Fraction(1, 4) * (
        3 + 2 * 4 * Fraction(1, 2) / Fraction(1, 4)
    ) / 30000
    margin = 1 - error - Fraction(35, 36)
    assert margin > 0
    print(f"Equation (11): minimum margin over 35/36 for m >= 30000 is {margin}")


def compositions(total, bins=6):
    if bins == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, bins - 1):
            yield (first,) + rest


def potentials(n, x):
    """Two independent Bellman upper certificates, in eighths.

    The first is for all states, the second for the closed A,B,D subsystem.
    See statement-review.md for the derivation from the table.
    """
    a, b, _, w, g, h = x
    live = a + b
    safe = w + g + h
    shortage = max(live + g + h - n // 2, 0)
    observed = max(b + g - n // 2, 0)
    adjustment = shortage - (2**n) * observed + 2 * a - live
    universal = (4 + 2**n) * (2 * safe + live) + adjustment - 2 * g
    risky = 4 * ((2**n) * live + adjustment)
    return universal, risky


@lru_cache(maxsize=None)
def continuation(n, rows):
    """Numerators of both conditional expected potentials, denominator 2^draws."""
    live, dead, w, q = rows
    assert sum(rows) == n
    den = 2 ** (live + q)
    mass = universal = risky = 0
    for a, g in product(range(live + 1), range(q + 1)):
        weight = comb(live, a) * comb(q, g)
        x = (a, live - a, dead, w, g, q - g)
        f, h = potentials(n, x)
        mass += weight
        universal += weight * f
        risky += weight * h
    assert mass == den
    return universal, risky, den


def verify_population(n):
    cap = n // 2
    # A stationary controller activates the G arms if their count is within cap.
    # The reachable set is W=cap and G+H=cap. The next counts have the same form.
    for g in range(cap + 1):
        rows, gain8, _ = advance((0, 0, 0, cap, 0, cap - g), (0, 0, 0, 0, g, 0))
        assert rows == (0, 0, cap, cap) and gain8 == 7 * n

    all_pairs = risky_pairs = maximizing = 0
    initial = (0, 0, 0, cap, cap, 0)
    for k in range(cap + 1):
        for active in compositions(k):
            for passive in compositions(n - k):
                x = tuple(i + j for i, j in zip(passive, active))
                rows, reward8, _ = advance(passive, active)
                f, h = potentials(n, x)
                ef, eh, den = continuation(n, rows)
                assert reward8 * den + ef <= (15 * cap + f) * den
                all_pairs += 1
                if not any(x[3:]):
                    assert not any(rows[2:])
                    assert reward8 * den + eh <= (12 * cap + h) * den
                    risky_pairs += 1
                if x == initial and reward8 == 8 * n:
                    assert active == (0, 0, 0, cap, 0, 0)
                    assert rows == (n, 0, 0, 0)
                    maximizing += 1
    assert maximizing == 1
    assert all_pairs == sum(comb(k + 5, 5) * comb(n - k + 5, 5) for k in range(cap + 1))
    assert risky_pairs == sum(comb(k + 2, 2) * comb(n - k + 2, 2) for k in range(cap + 1))
    print(f"N={n:2}: {all_pairs:6} feasible state-action counts, {risky_pairs:5} risky counts")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all checks are enabled.")
    verify_model()
    for n_arms in range(2, 11, 2):
        verify_population(n_arms)
    print("PASS: all sampled sizes, exact 15/16 universal and 3/4 risky upper certificates")
