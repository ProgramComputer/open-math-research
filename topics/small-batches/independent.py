"""Independent checks of the k = 3 and k = 7 instances of Dobson and Nambimadom §4.1.

Run with python3 independent.py. Only the standard library is needed.
Every batch has duration one. Jobs are labelled within each family.
"""

from fractions import Fraction
from itertools import combinations, permutations
from math import factorial


def check(condition):
    if not condition:
        raise AssertionError("independent scheduling check failed")


def volume(jobs):
    return sum(job[2] for job in jobs)


def weight(jobs):
    return sum(job[3] for job in jobs)


def greedy_family(jobs, k, capacity):
    """Enumerate all labelled orders, retaining precisely the density orders."""
    allocations = set()
    ties = 0
    for order in permutations(jobs):
        if any(x[3] * y[2] < y[3] * x[2] for x, y in zip(order, order[1:])):
            continue
        ties += 1
        batches = []
        for job in order:
            for group in batches:
                if volume(group) + job[2] <= capacity:
                    group.append(job)
                    break
            else:
                batches.append([job])
        allocations.add(tuple(tuple(sorted(group)) for group in batches))
    check(ties == factorial(k - 1) and len(allocations) == 1)
    return allocations.pop()


def cost(batches, jobs, capacity):
    """Sequence by increasing time per batch weight and sum individual costs."""
    check(sorted(job for group in batches for job in group) == sorted(jobs))
    for group in batches:
        check(len({job[0] for job in group}) == 1 and volume(group) <= capacity)
    order = sorted(batches, key=lambda group: Fraction(1, weight(group)))
    # A tie can only permute equal total weights at the same unit-length slots.
    return sum(t * job[3] for t, group in enumerate(order, 1) for job in group)


def optimum_lower_bound(families, capacity):
    """Bound completed weight at each integer time, independently of greedy.

    In each family test all subsets for the largest weight in one batch.
    Credit all its jobs for any allocation of two or more slots. Combining
    these bounds over families gives a bound for every schedule prefix.
    All jobs accrue holding cost until completion. Sum lower bounds on
    unfinished weight over the first 2 slots per family, ignoring later cost.
    """
    horizon = 2 * len(families)
    done = [0] * (horizon + 1)
    total = 0
    for family in families:
        total += weight(family)
        best = max(weight(subset)
                   for size in range(len(family) + 1)
                   for subset in combinations(family, size)
                   if volume(subset) <= capacity)
        credit = (0, best, weight(family))
        done = [max(done[t - s] + credit[s] for s in range(min(t, 2) + 1))
                for t in range(horizon + 1)]
    return sum(total - done[t] for t in range(horizon))


def instance(k, scales):
    capacity = 1000 * k + 1
    # Tuple fields are family, local identifier, volume and holding cost.
    # Present the jobs in an order different from the greedy order.
    data = [(1000, 999), (2, 2)] + [(1000, 1001)] * (k - 1)
    families = [[(f, j, v, w * scale) for j, (v, w) in enumerate(data)]
                for f, scale in enumerate(scales)]
    jobs = [job for family in families for job in family]
    check(len(jobs) == (k + 1) * len(scales))
    check(all(0 < k * v < capacity and w > 0 for _, _, v, w in jobs))
    greedy = [group for family in families for group in greedy_family(family, k, capacity)]
    comparison = [[job for job in family if job[2] == v]
                  for family in families for v in (1000, 2)]
    g, c = cost(greedy, jobs, capacity), cost(comparison, jobs, capacity)
    lower = optimum_lower_bound(families, capacity)
    margin = (k + 1) * g - (k + 4) * c
    check(lower == c and margin > 0)
    print(f"k={k}, {len(jobs)} jobs, greedy {g}, comparator {c}, optimum lower bound {lower}")
    print(f"Ratio {Fraction(g, c)} > {Fraction(k + 4, k + 1)}, margin {margin}")


if __name__ == "__main__":
    instance(7, [6, 6, 1, 1, 1, 1])
    instance(3, [16, 8, 8, 4, 4, 4, 2, 2, 2, 1])
