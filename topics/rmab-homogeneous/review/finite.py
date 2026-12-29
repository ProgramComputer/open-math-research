"""Exact checks for the finite-population optimum of the six-state bandit.

Run with python3 finite.py (Python 3.10+, standard library only).
Enumerations are diagnostics. See finite-review.md for the all-size argument.
"""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb

# Fixed order A, B, D, W, G, H. Row kinds identify the complete next-state law.
# AB and GH give independent fair draws on each arm. D and W are deterministic.
# Rewards are integers in eighths.
ROWS = (
    (("AB", 8), ("D", 0)),
    (("D", 0), ("AB", 8)),
    (("D", 0), ("D", 8)),
    (("GH", 7), ("AB", 8)),
    (("AB", 8), ("W", 7)),
    (("W", 7), ("AB", 8)),
)


def counts(n, width=6):
    if width == 1:
        yield (n,)
    else:
        for first in range(n + 1):
            for tail in counts(n - first, width - 1):
                yield (first,) + tail


def controls(x, budget):
    if not x:
        yield ()
    else:
        for k in range(min(x[0], budget) + 1):
            for tail in controls(x[1:], budget - k):
                yield (k,) + tail


def shape(x):
    a, b_label, _, w, g, h = x
    return w, g + h, a + b_label


def step(b, x, active):
    """Return expected reward and the deterministic successor shape (p,q,l)."""
    assert len(x) == len(active) == 6 and sum(x) == 2 * b
    assert all(0 <= k <= n for n, k in zip(x, active)) and sum(active) <= b
    totals = dict.fromkeys(("AB", "D", "W", "GH"), 0)
    reward8 = 0
    for rows, n, k in zip(ROWS, x, active):
        for (dest, units), m in zip(rows, (n - k, k)):
            totals[dest] += m
            reward8 += units * m
    assert sum(totals.values()) == 2 * b
    return Q(reward8, 8), (totals["W"], totals["GH"], totals["AB"])


def labels(b, p, q, live):
    """Enumerate fair label counts conditional on (W, G+H, A+B)."""
    d = 2 * b - p - q - live
    assert d >= 0
    for j in range(live + 1):
        for g in range(q + 1):
            x = (live - j, j, d, p, g, q - g)
            prob = Q(comb(live, j) * comb(q, g), 2 ** (live + q))
            yield x, prob


@lru_cache(maxsize=None)
def excess(n, threshold):
    """Expected positive part of Bin(n,1/2) minus an integer threshold."""
    return Q(sum(comb(n, j) * max(0, j - threshold) for j in range(n + 1)), 2**n)


def balanced(b, h):
    return 2 * b - Q(h, 4) - excess(b, h)


def phase(b, p, q, live):
    # Unpaid D count has mean excess(live + q, p - c).
    c = b - live - q
    assert c >= 0
    return 2 * b - Q(p + q, 8) - excess(live + q, p - c)


def values_and_quantile(b):
    values = [balanced(b, h) for h in range(b + 1)]
    opt = max(values)
    if b <= 2:
        assert opt == 2 * b * Q(7, 8)
    else:
        assert opt > 2 * b * Q(7, 8)
    assert opt <= 2 * b * Q(15, 16)
    cdf = 0
    quantile = None
    for h in range(b + 1):
        cdf += Q(comb(b, h), 2**b)
        if quantile is None and cdf >= Q(3, 4):
            quantile = h
        if h < b:
            assert values[h + 1] - values[h] == Q(3, 4) - cdf
    assert values[quantile] == opt
    return values, opt


def check_staggered(b):
    """All candidate recurrent shapes, including unequal alternating cohorts."""
    values, opt = values_and_quantile(b)
    best = Q(-1)
    num = 0
    for p, q in product(range(b + 1), repeat=2):
        for live in range(b - max(p, q) + 1):
            num += 1
            r1 = phase(b, p, q, live)
            r2 = phase(b, q, p, live)
            assert r1 <= 2 * b - Q(p + q, 8) - excess(b, p)
            assert r1 + r2 <= values[p] + values[q] <= 2 * opt
            best = max(best, (r1 + r2) / 2)
    assert best == opt
    return num


def protect(b, h, x):
    """A stationary comparator for target h, with passive fallback."""
    _, j, d, _, g, _ = x
    p, q, live = shape(x)
    k = b - h
    if x == (0, 0, 0, b, b, 0):
        return (0, 0, 0, k, h, 0)
    if p == q == h and live >= k:
        busy = min(j, k)
        return (0, busy, min(d, b - g - busy), 0, g, 0)
    return (0,) * 6


def check_balanced_policy(b):
    initial = (0, 0, 0, b, b, 0)
    num = 0
    for h in range(b + 1):
        k = b - h
        _, nxt = step(b, initial, protect(b, h, initial))
        assert nxt == (h, h, 2 * k)
        for live in range(k, 2 * k + 1):
            avg = hit = prob = Q(0)
            for x, weight in labels(b, h, h, live):
                num += 1
                r, (p1, q1, l1) = step(b, x, protect(b, h, x))
                assert p1 == q1 == h and k <= l1 <= live
                assert l1 == k or x[0] > 0
                prob += weight
                avg += weight * r
                if l1 == k:
                    hit += weight
            assert prob == 1 and hit >= Q(1, 2**live)
            if live == k:
                assert hit == 1 and avg == balanced(b, h)
    return num


def check_safe_price(b):
    """One-step optimality on the full-safe trajectory for a different dual."""
    # Check both actions satisfy each Bellman inequality at g=1, price=0.
    price8 = (0, 0, 0, 1, 1, 1)
    for i, rows in enumerate(ROWS):
        scores = []
        for dest, units in rows:
            terminal8 = sum(price8["ABDWGH".index(y)] for y in dest)
            scores.append(units + Q(terminal8, len(dest)))
        assert max(scores) <= 8 + price8[i]
        if i >= 3:
            assert scores == [8, 8]
    for g in range(b + 1):
        x = (0, 0, 0, b, g, b - g)
        r, nxt = step(b, x, (0, 0, 0, 0, g, 0))
        assert nxt == (b, b, 0) and r == 2 * b * Q(7, 8)
        assert r + Q(nxt[0] + nxt[1], 8) == 2 * b


def b_first(b, x):
    _, j, d, _, _, _ = x
    busy = min(j, b)
    return (0, busy, min(b - busy, d), 0, 0, 0)


def d_first(b, x):
    _, j, d, _, _, _ = x
    busy = min(d, b)
    return (0, min(b - busy, j), busy, 0, 0, 0)


def check_lp_choices(b, x, outcomes):
    """Check the fluid maximizer over all integral first counts on A,B,D.

    The continuation value from a symmetric fluid next state with live mass l
    is h*(b+l/2) for h more stages. The analytic proof also covers real plans.
    """
    a, j, d, _, _, _ = x
    max_now = a + min(b, j + d)
    max_live = a + min(j, b)
    b_action, d_action = b_first(b, x), d_first(b, x)
    assert outcomes[b_action] == (max_now, (0, 0, max_live))
    assert outcomes[d_action][0] == max_now
    for action, (reward, (p, q, live)) in outcomes.items():
        assert p == q == 0 and live <= max_live and reward <= max_now
        if (reward, live) == (max_now, max_live):
            assert action == b_action
        for remaining in (1, 2, 7):
            score = reward + remaining * (b + Q(live, 2))
            upper = max_now + remaining * (b + Q(max_live, 2))
            assert (score == upper) == (action == b_action)
    if a + j >= b:
        assert b <= max_live <= a + j
        if a == 0:
            assert max_live == b
    if a == 0:
        assert outcomes[d_action][1][2] == max(0, j - b)


def check_actions(b):
    """Inspect every feasible state-action multiplicity vector at this size."""
    n = 2 * b
    num = 0
    best_preserving = {}
    for x in counts(n):
        p, q, live = shape(x)
        outcomes = {act: step(b, x, act) for act in controls(x, b)}
        num += len(outcomes)
        keep = []
        for act, (reward, (p1, q1, l1)) in outcomes.items():
            assert 2 * (p1 + q1) + l1 <= 2 * (p + q) + live
            if 2 * (p1 + q1) + l1 == 2 * (p + q) + live:
                assert (p1, q1, l1) == (q, p, live)
                keep.append(reward)
        assert bool(keep) == (x[1] + x[4] <= b)
        if keep:
            best_preserving[x] = max(keep)
        if p == q == 0:
            check_lp_choices(b, x, outcomes)
        if x == (0, 0, 0, b, b, 0):
            choices = {a for a, (r, _) in outcomes.items() if r == n}
            assert choices == {(0, 0, 0, b, 0, 0)}
            assert outcomes[next(iter(choices))][1] == (0, 0, n)
    assert num == sum(comb(k + 5, 5) * comb(n - k + 5, 5) for k in range(b + 1))
    # For every shape, use independent binomial weights to test preservation.
    for p, q, live, _ in counts(n, 4):
        mass = val = Q(0)
        for x, prob in labels(b, p, q, live):
            if x in best_preserving:
                val += prob * best_preserving[x]
                mass += prob
        assert (mass == 1) == (q + live <= b)
        if mass == 1:
            assert val == phase(b, p, q, live)
    for policy, live, target in ((b_first, b, Q(3, 4)), (d_first, 0, Q(1, 2))):
        avg = Q(0)
        for x, prob in labels(b, 0, 0, live):
            r, nxt = step(b, x, policy(b, x))
            assert nxt == (0, 0, live)
            avg += prob * r
        assert avg / n == target
    return num


def main():
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    total_actions = total_shapes = total_policy = 0
    for b in range(1, 33):
        check_safe_price(b)
        total_shapes += check_staggered(b)
        if b <= 10:
            total_policy += check_balanced_policy(b)
        if b <= 5:
            num = check_actions(b)
            total_actions += num
            values, best = values_and_quantile(b)
            opt_h = [i for i, v in enumerate(values) if v == best]
            print(f"N={2*b:2}  actions={num:6}  max per arm={best/(2*b)}  h={opt_h}")
    print(f"PASS: {total_actions} state-action count vectors for b=1..5")
    print(f"PASS: {total_policy} balanced-controller states for b=1..10")
    print(f"PASS: {total_shapes} recurrent phase triples for b=1..32")
    print("PASS: B-first and D-first count checks on the risky subsystem")
    print("PASS: safe-price Bellman inequalities and the 7/8 controller for b=1..32")


if __name__ == "__main__":
    main()
