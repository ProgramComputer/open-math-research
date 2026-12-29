"""Run python3 independent.py with the standard library and assertions enabled."""
from collections import Counter
from fractions import Fraction
from itertools import combinations


def first_fit(demand, capacity, copies):
    """Yield the full ordered bins after each pass. Positions identify items."""
    bins = []
    for _ in range(copies):
        for identity, size in enumerate(demand):
            assert 0 < size <= capacity
            for bucket in bins:
                if identity in bucket:
                    continue
                if sum(demand[item] for item in bucket) + size <= capacity:
                    bucket.append(identity)
                    break
            else:
                bins.append([identity])
        yield tuple(map(tuple, bins))


def check_legal(bins, demand, capacity, copies):
    assert Counter(item for b in bins for item in b) == Counter(
        {i: copies for i in range(len(demand))})
    for b in bins:
        assert len(set(b)) == len(b) > 0
        assert sum(demand[i] for i in b) <= capacity


def check(r):
    capacity = 83
    sizes = (12, 28, 41, 42, 43)
    count = 6 * r
    demand = [size for size in sizes for _ in range(count)]
    first, both = first_fit(demand, capacity, 2)
    check_legal(first, demand, capacity, 1)
    check_legal(both, demand, capacity, 2)

    def by_size(bins):
        return [tuple(demand[i] for i in b) for b in bins]

    assert by_size(first) == (
        [(12,) * 6] * r + [(28, 28)] * (3 * r) + [(41, 41)] * (3 * r)
        + [(42,)] * count + [(43,)] * count)
    assert by_size(both) == (
        [(12,) * 6] * r + [(28, 28, 12, 12)] * (3 * r) + [(41, 41)] * (3 * r)
        + [(42, 28)] * count + [(43,)] * count + [(41, 41)] * (3 * r)
        + [(42,)] * count + [(43,)] * count)

    # Find a full two-bin partition of one item of each size.
    slots = range(len(sizes))
    left = next(g for n in slots for g in combinations(slots, n)
                if sum(sizes[i] for i in g) == capacity)
    right = tuple(i for i in slots if i not in left)
    packing = [tuple(count * i + j for i in group)
               for _ in range(2) for j in range(count) for group in (left, right)]
    check_legal(packing, demand, capacity, 2)
    assert len(packing) * capacity == 2 * sum(demand)
    assert (len(first), len(both), len(packing)) == (19 * r, 34 * r, 24 * r)
    assert Fraction(len(both), len(packing)) == Fraction(17, 12)
    assert len(both) - Fraction(11, 8) * len(packing) == r


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    # Two distinct unit items can share a bin. Their second occurrences cannot.
    assert list(first_fit([1, 1], 4, 2)) == [((0, 1),), ((0, 1), (0, 1))]
    # SAGT section 5.1 example. The 11 can share its bin with the next 10.
    assert list(first_fit([10, 20, 11], 31, 2))[-1] == ((0, 1), (2, 0), (1, 2))
    for r in range(1, 13):
        check(r)
    print('PASS: identity test, SAGT example and ordered packings for r = 1 through 12')
