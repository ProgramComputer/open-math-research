"""Independent replay of the SAGT 2024 section 5.2 example under review.

Run with Python 3.9+ and the standard library. Identities are list indices.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


def first_fit(ordered, sizes, capacity, copies):
    """Scan the bins in order, retaining their contents across all copies."""
    bins, space = [], []
    for item in ordered * copies:
        for j, remaining in enumerate(space):
            if remaining >= sizes[item] and item not in bins[j]:
                break
        else:
            j = len(bins)
            bins.append([])
            space.append(capacity)
        bins[j].append(item)
        space[j] -= sizes[item]
    return bins


def check_packing(bins, sizes, capacity, copies):
    """Check the multiset of identities independently of the placement rule."""
    counts = Counter()
    for contents in bins:
        assert 0 < len(contents) == len(set(contents))
        assert all(0 <= item < len(sizes) for item in contents)
        assert sum(sizes[item] for item in contents) <= capacity
        counts.update(contents)
    assert counts == Counter({i: copies for i in range(len(sizes))})


def full_patterns(sizes, capacity):
    """Exhaust all candidate bins for the nine-item instance."""
    for include in product((0, 1), repeat=len(sizes)):
        pattern = tuple(i for i, bit in enumerate(include) if bit)
        if sum(sizes[i] for i in pattern) == capacity:
            yield pattern


def check(h, exhaustive=False):
    sizes = (h, h) + (1,) * (h + 1)
    copies = capacity = 2 * h
    units = tuple(range(2, len(sizes)))
    assert all(0 < s <= capacity for s in sizes)
    ordered = tuple(sorted(range(len(sizes)), key=sizes.__getitem__, reverse=True))
    packing = first_fit(ordered, sizes, capacity, copies)
    check_packing(packing, sizes, capacity, copies)
    assert packing == [[0, 1], list(units)] * copies
    used = len(packing)
    assert used == 4 * h

    # Enumerate full mixed bins by choosing their contents directly.
    mixed = [(i,) + u for i in (0, 1) for u in combinations(units, h)]
    certificate = mixed + [(0, 1)] * (copies - len(mixed) // 2)
    check_packing(certificate, sizes, capacity, copies)
    lower, remainder = divmod(copies * sum(sizes), capacity)
    assert remainder == 0 and lower == len(certificate) == 3 * h + 1
    gap = 9 * used - 11 * lower - 6
    assert gap == 3 * h - 17 and (gap > 0) == (h >= 6)
    assert Fraction(4, 3) - Fraction(used, lower) == Fraction(4, 3 * lower)
    assert Fraction(used) - Fraction(11 * lower, 9) == Fraction(3*h - 11, 9)
    assert used <= Fraction(11 * lower, 9) + copies

    if exhaustive:
        assert h == 6
        patterns = list(full_patterns(sizes, capacity))
        assert len(patterns) == 15 and set(patterns) == set(certificate)
        # Use every full pattern once. Complete the missing multiplicities
        # directly from the list of identities still owed to the instance.
        counts = Counter(i for b in patterns for i in b)
        deficits = [tuple(i for i in range(len(sizes)) if counts[i] < t)
                    for t in range(1, copies + 1)]
        rebuilt = patterns + [b for b in deficits if b]
        check_packing(rebuilt, sizes, capacity, copies)
        assert Counter(rebuilt) == Counter(certificate)
        trials = 0
        for halves in permutations((0, 1)):
            for tail in permutations(units):
                replay = first_fit(halves + tail, sizes, capacity, copies)
                check_packing(replay, sizes, capacity, copies)
                assert replay == [list(halves), list(tail)] * copies
                trials += 1
        assert trials == 10080
        print(f"h=6, k={copies}, FFD={used}, OPT={lower}, "
              f"{9*used} > {11*lower+6}, tie orders={trials}, "
              f"full patterns={len(patterns)}")


def check_general(h, k):
    """Reconstruct the manuscript's cyclic placement by individual bin."""
    sizes = (h, h) + (1,) * (h + 1)
    capacity = 2 * h
    replay = first_fit(tuple(range(len(sizes))), sizes, capacity, k)
    check_packing(replay, sizes, capacity, k)
    assert len(replay) == 2 * k

    volume = sum(sizes) * k
    lower = (volume + capacity - 1) // capacity
    t = lower - k
    assert 1 <= t <= k <= 2 * t
    certificate = [(0, 1)] * (k - t)
    for j in range(2 * t):
        visits = range(j, k * (h + 1), 2 * t)
        certificate.append((j // t,) + tuple(2 + v // k for v in visits))
    check_packing(certificate, sizes, capacity, k)
    assert len(certificate) == lower

    if h == k:
        surplus = 9 * len(replay) - 11 * lower - 6
        assert lower == (3 * k) // 2 + 1
        assert 2 * surplus == 3 * k - (23 if k % 2 else 34)
        assert (surplus > 0) == (k == 9 or k >= 11)
        assert len(replay) - Fraction(11 * lower, 9) >= Fraction(k, 6) - Fraction(11, 9)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without optimization so the checks run.")
    for h in range(2, 33):
        check(h, exhaustive=(h == 6))
    print("PASS for h=2..32. The proposed bound fails exactly for h>=6 in this range.")
    for h, k in product(range(2, 33), range(1, 33)):
        check_general(h, k)
    print("PASS for 992 cyclic packings, h=2..32, k=1..32, and diagonal parity checks.")
