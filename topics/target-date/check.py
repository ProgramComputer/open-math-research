"""Exact checks of the lower family and the strict run bound. Python 3.9+."""

from functools import lru_cache
from itertools import product


def minimum_bins(items, delta, capacity):
    """Partition into bins whose requests have a common feasible date."""
    if not items:
        return 0
    if (sum(x for _, x in items) <= capacity and
            max(t for t, _ in items)-min(t for t, _ in items) < delta):
        return 1

    # Each bin is represented by the subset of requests it contains.
    # For each nonempty state one bin must contain its least set bit.
    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 0
        first = mask & -mask
        rest = mask ^ first
        sub = rest
        best = len(items)
        while True:
            pack = [r for i, r in enumerate(items) if (sub | first) >> i & 1]
            if (sum(x for _, x in pack) <= capacity and
                    max(t for t, _ in pack)-min(t for t, _ in pack) < delta):
                best = min(best, 1+solve(rest ^ sub))
            if not sub:
                return best
            sub = (sub-1) & rest

    return solve((1 << len(items))-1)


def replay(items, delta, capacity):
    """Choose dates in arrival order, reoptimizing bins on each test."""
    buckets = {}
    counts = {}
    trace = []
    previous = -1
    for request in items:
        t, x = request
        assert t >= previous and 0 < x <= capacity
        previous = t
        deadline = t+delta
        chosen = deadline
        for d in sorted(buckets):
            if t < d <= deadline:
                cost = minimum_bins(buckets[d]+[request], delta, capacity)
                if cost == counts[d]:
                    chosen = d
                    break
        assert t < chosen <= deadline
        buckets.setdefault(chosen, []).append(request)
        counts[chosen] = minimum_bins(buckets[chosen], delta, capacity)
        trace.append(chosen)
    return trace, sum(counts.values())


def family(n, distinct):
    delta = 2*n+1 if distinct else n+1
    # A common denominator makes all item sizes integral.
    capacity = 4**(n+1)
    items, expected, offline = [], [], []
    for i in range(1, n+1):
        a = (i-1)*delta
        b = a+2*(n-i)+1 if distinct else a+delta-i
        c = b+int(distinct)
        r = 4**i
        items.extend([(a, r//2), (b, 3*r//4), (c, capacity-r)])
        expected.extend([a+delta, a+delta, c+delta])
        # Store indices to ensure the witness uses each item exactly once.
        k = 3*(i-1)
        offline.append((c+1, [k, k+2]+([k-2] if i > 1 else [])))
    offline.append((items[-2][0]+delta, [len(items)-2]))
    if distinct:
        assert len({t for t, x in items}) == 3*n
    trace, cost = replay(items, delta, capacity)
    assert trace == expected and cost == 2*n
    assert sorted(j for _, ids in offline for j in ids) == list(range(3*n))
    for day, ids in offline:
        assert all(items[j][0] < day <= items[j][0]+delta for j in ids)
        assert sum(items[j][1] for j in ids) <= capacity
    assert len(offline) == n+1 and sum(x for t, x in items) > n*capacity
    if n <= 4:
        assert minimum_bins(items, delta, capacity) == n+1


def short_cases():
    cases = 0
    for delta in (2, 3):
        for gaps in product(range(3), repeat=3):
            times = [0]
            for gap in gaps:
                times.append(times[-1]+gap)
            for sizes in product(range(1, 5), repeat=4):
                items = list(zip(times, sizes))
                days, cost = replay(items, delta, 4)
                optimum = minimum_bins(items, delta, 4)
                used = sorted(set(days))
                runs = 1+sum(b-a >= delta for a, b in zip(used, used[1:]))
                assert cost+runs <= 2*optimum
                cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in range(1, 101):
        family(n, False)
        family(n, True)
    print("Both constructions passed for n = 1 through 100.")
    print("Direct offline optimization agreed for n = 1 through 4.")
    print("Strict run bound passed for", short_cases(), "short inputs.")
