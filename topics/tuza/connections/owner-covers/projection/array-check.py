"""Check a local packing choice in each exceptional component (Python 3.10+)."""
from fractions import Fraction
from itertools import combinations, product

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


def mean(repeated):
    # By relabeling, the first repeated columns have jointly occupied sides.
    groups = [[(e, i) for e in pairs if i in e] for i in range(repeated)]
    groups.extend([[(e, i)] for e in pairs for i in e if i >= repeated])
    counts = {}
    for bits in product((0, 1), repeat=len(groups)):
        fixed = {pos for group, bit in zip(groups, bits) if bit for pos in group}
        gain = score(fixed)
        counts[gain] = counts.get(gain, 0) + 2**bits.count(0)
    den = 3**len(groups)
    assert sum(counts.values()) == den
    return Fraction(sum(x*w for x, w in counts.items()), den)


for k in range(5):
    value = mean(k)
    assert value > Fraction(4, 3)
    print(f'{k} repeated columns: {value}')
