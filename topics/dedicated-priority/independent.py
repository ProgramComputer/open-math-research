"""Independent exact review using the source's order 1=C, 2=A, 3=B.

Run with python3 independent.py. No imports from the proposed certificate.
All rates are integer multiples of 1/10000 per unit time. Baselines are
continuous discounted costs unless explicitly scaled to stage-cost units.
"""

from fractions import Fraction
from itertools import combinations


unit = 10000
jobs = frozenset({1, 2, 3})
cost = {1: 3, 2: 1, 3: 1}
edge = {(1, 1): 1000, (2, 1): unit, (2, 2): 4 * unit,
        (3, 1): unit, (3, 3): 6 * unit}
arrivals = {1: 1, 2: 1, 3: 1}
traffic = {j: Fraction(arrivals[j], edge[j, j]) for j in jobs}
assert all(x < 1 for x in traffic.values())
assert traffic[1] - sum(Fraction(edge[j, 1], edge[1, 1]) * (1 - traffic[j])
                        for j in (2, 3)) < 1
for j in (2, 3):
    assert {i for i, k in edge if k == j} == {j}
    assert cost[j] * edge[j, j] > cost[1] * edge[j, 1]
service = sum(max(w for (i, _), w in edge.items() if i == j) for j in jobs)
arrival = sum(arrivals.values())
clock = arrival + service
scale = Fraction(clock + unit, unit)
assert clock == 101003
future = Fraction(sum(cost[j] * arrivals[j] for j in jobs), unit)
# The last expression integrates rate times t against exp(-t) on [0, infinity).


def subsets(xs):
    for size in range(len(xs) + 1):
        for group in combinations(sorted(xs), size):
            yield frozenset(group)


def matching(x):
    for m in subsets(edge):
        users = {i for i, j in m}
        assigned = {j for i, j in m}
        if len(users) == len(assigned) == len(m) and assigned <= x:
            yield m


def holding(x):
    return sum(cost[j] for j in x)


def departures(x, m, table):
    return sum(edge[i, j] * table[x - {j}] for i, j in m)


# A match with the indicated row and column pair has one busy server.
witness = {
    frozenset(): (),
    frozenset({1}): ((2, 1),),
    frozenset({2}): ((2, 2),),
    frozenset({3}): ((3, 3),),
    frozenset({1, 2}): ((3, 1), (2, 2)),
    frozenset({1, 3}): ((2, 1), (3, 3)),
    frozenset({2, 3}): ((2, 2), (3, 3)),
    jobs: ((2, 1), (3, 3)),
}
clear, before, after = {}, {}, {}
count = 0
for x in subsets(jobs):
    exact, low, high = {}, {}, {}
    for m in matching(x):
        count += 1
        # Competing exponential events. Stop at the first arrival and
        # give either no terminal charge, or the exact all-idle cost from
        # that time, which dominates any continuation path by path.
        denom = unit + sum(edge[e] for e in m)
        base = unit * holding(x)
        exact[m] = Fraction(base + departures(x, m, clear), denom)
        low[m] = Fraction(base + departures(x, m, before), denom + arrival)
        terminal = sum(arrivals[j] * (holding(x) + cost[j] + future) for j in jobs)
        high[m] = Fraction(base + departures(x, m, after) + terminal, denom + arrival)
    w = frozenset(witness[x])
    clear[x] = min(exact.values())
    assert exact[w] == clear[x]
    before[x] = min(low.values())
    after[x] = high[w]
assert count == 39
assert clear[jobs] == Fraction(68, 35)
assert min(v for m, v in exact.items() if (2, 2) in m) - clear[jobs] == Fraction(4, 185)


def step(x, m, table, outside):
    """One potential event, including unused server clocks."""
    unused = service - sum(edge[e] for e in m)
    assert unused >= 0
    total = unit * holding(x) + unused * table[x] + departures(x, m, table)
    for j in jobs:
        y = outside(holding(x) + cost[j]) if j in x else table[x | {j}]
        total += arrivals[j] * y
    return Fraction(total, unit + clock)


lo = {x: v - Fraction(1, 1000) for x, v in clear.items()}
hi = {x: v + Fraction(1, 200) for x, v in clear.items()}
first, direct = [], []
for x in subsets(jobs):
    for m in matching(x):
        lower = step(x, m, lo, lambda g: 0)
        assert lo[x] <= lower
        if m == frozenset(witness[x]):
            assert step(x, m, hi, lambda g: g + Fraction(1, 200)) <= hi[x]
        if x == jobs and (2, 2) in m:
            first.append(lower)
            # All three arrivals at 111 end this alternative lower-bound
            # calculation. A self-transition allows unrestricted continuation.
            direct.append(step(x, m, before, lambda g: 0))
assert len(first) == 5
assert min(first) * scale == Fraction(1525693, 70000)
assert hi[jobs] * scale == Fraction(302705181, 14000000)
gap = min(first) - hi[jobs]
assert gap * scale == Fraction(2433419, 14000000)
assert gap == Fraction(2433419, 155404200)
assert min(direct) >= min(first)
assert after[jobs] <= hi[jobs]
assert min(direct) - after[jobs] > Fraction(1, 50)
print("State-action pairs and priority choices", count, len(first))
print("Certificate gap in discrete stage costs", gap * scale)
print("Certificate gap in continuous holding costs", gap)
print("First-arrival lower bound for priority", min(direct))
print("First-arrival upper bound for witness", after[jobs])
print("Independent continuous gap", min(direct) - after[jobs])
