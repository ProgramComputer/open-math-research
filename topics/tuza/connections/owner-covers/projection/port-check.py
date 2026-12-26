"""Boundary expectations for a twelve-vertex array, using only Python 3.10+."""

from fractions import Fraction as Q
from itertools import combinations, product

# The same local score as array-check.py.
indices = range(4)
pairs = list(combinations(indices, 2))


def score(occupied):
    """Maximize rows + columns - lost square faces."""
    best = -6
    available = [k for k in indices if not any((block, k) in occupied
                                                for block in pairs if k in block)]
    for r in range(5):
        for rows in combinations(indices, r):
            for m in range(len(available) + 1):
                for cols in combinations(available, m):
                    loss = sum(all(i in rows for i in indices if i not in block)
                               or all((block, k) in occupied or k in cols for k in block)
                               for block in pairs)
                    best = max(best, r + m - loss)
    return best


# Each of the six square digits records occupied column positions as a bit mask.
def gain(digits):
    occupied = {(block, k) for block, mask in zip(pairs, digits)
                for j, k in enumerate(block) if mask & (1 << j)}
    return Q(score(occupied))


def test():
    table = {digits: gain(digits) for digits in product(range(4), repeat=6)}
    # Integrate ordinary squares independently with probabilities 4,2,2,1 over 9.
    # 4 denotes a square averaged out in this way.
    for j in range(6):
        old = list(table)
        for digits in old:
            if digits[j] != 0:
                continue
            def sub(k):
                return digits[:j] + (k,) + digits[j+1:]
            table[sub(4)] = sum(w * table[sub(k)] for k, w in enumerate((4, 2, 2, 1))) / 9

    for d in range(7):
        single_rows = []
        forced = []
        for ports in combinations(range(6), d):
            total = Q(0)
            for choice in product(range(3), repeat=d):
                digits = [4]*6
                for j, occ in zip(ports, choice):
                    digits[j] = occ
                x = table[tuple(digits)]
                total += x * 2**choice.count(0)
                forced.append(x)
            single_rows.append(total / 4**d)
        lower = min(single_rows) - Q(4, 3)
        charge = max(Q(0), Q(4, 3) - min(forced))
        assert lower >= (1 - Q(d, 6)) * charge
        print(d, lower, charge)


if not __debug__:
    raise SystemExit('Enable assertions for this check.')
test()
