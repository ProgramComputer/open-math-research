"""A two-center obstruction when hostile residuals may be arbitrary.

This is not a counterexample to Tuza's inequality.
"""
from itertools import product

import verify as v
import mixed


def run():
    hard7 = {f: v.independent(f, 7, 3) for f in v.triangle_free_masks(7)
             if not v.independent(f, 7, 4)}
    bad = mixed.unhandled(hard7, 3)
    if any((f | g) & 7 for f, g in bad):
        raise ValueError('Unexpected common terminal edge')
    small = v.matchings(6, 2)
    large = v.matchings(7, 3)
    total = 0
    for x in range(3):
        for a, b in product(small, large):
            if a & ~v.inside[63 ^ (1 << x)] or b & ~v.inside[127 ^ (1 << x)]:
                continue
            total += 1
            if not any(not a & f and not b & g for f, g in bad):
                raise ValueError(('Central triangle', x, a, b))
    print('Central triangle and two full matchings', total)
    for size, family in [(6, v.hard6), (7, hard7)]:
        masks = v.matchings(size, 3)
        for a in masks:
            if not any(not f & (a | 7) for f in family):
                raise ValueError(('No central triangle', size, a))
        print('Full terminal matchings without a central triangle', size, len(masks))
    print('PASS')


if __name__ == '__main__':
    run()
