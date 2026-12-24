"""Additional check for degree-seven vertices with a degree-eight neighbor.

Run python3 -B mixed.py beside verify.py. Standard library only.
"""
from collections import defaultdict
from itertools import product

import verify as v


def group(family, c):
    vertices = (1 << c)-1
    table = defaultdict(lambda: defaultdict(list))
    for f, triples in family.items():
        signature = frozenset(t & vertices for t in triples)
        table[f & v.inside[vertices]][signature].append(f)
    return table


def shared_saving(a, b, c):
    vertices = (1 << c)-1
    common = a & v.inside[vertices]
    for i in range(15):
        e = 1 << i
        if common & e:
            x4 = v.independent(a ^ e, 6, 4)
            y4 = v.independent(b ^ e, 7, 4)
            if x4 and y4:
                return True
            if x4 and any(not x & y & vertices for x in x4
                          for y in v.independent(b ^ e, 7, 3)):
                return True
            if y4 and any(not x & y & vertices for y in y4
                          for x in v.independent(a ^ e, 6, 3)):
                return True
    return False


def unhandled(hard7, c):
    left, right = group(v.hard6, c), group(hard7, c)
    bad = []
    for common, records in left.items():
        for i, j in product(records, right[common]):
            if all(p & q for p in i for q in j):
                for a, b in product(records[i], right[common][j]):
                    if not shared_saving(a, b, c):
                        bad.append((a, b))
    return bad


def run():
    v.contains_bad = v.single_table()
    _, pairs = v.pair_list(4)
    if any(a & v.inside[15] != v.inside[15] for a, b in pairs):
        raise ValueError('Nonclique on four common terminals')
    hard7 = {f: v.independent(f, 7, 3) for f in v.triangle_free_masks(7)
             if not v.independent(f, 7, 4)}
    small = v.matchings(6, 2)
    large = v.matchings(7, 3)
    for c in range(3, 7):
        common = v.inside[(1 << c)-1]
        bad = unhandled(hard7, c)
        if bad and c != 3:
            raise ValueError(('Unhandled codegree', c))
        tested = remaining = 0
        for link in v.rooted_links(c):
            for x in range(c):
                for b in large:
                    if b & ~v.inside[127 ^ (1 << x)] or b & common & ~link:
                        continue
                    tested += 1
                    options = [a for a in small if not a & ~link
                               and not a & ~v.inside[63 ^ (1 << x)]
                               and not a & b & common]
                    if not options:
                        raise ValueError(('Cannot pack', c, link, b, x))
                    # No condition on edges in the larger terminal set
                    # outside the common vertices, other than avoiding b.
                    candidates = [f for f, g in bad if not g & b
                                  and not f & ~link]
                    if all(any(not a & f for f in candidates) for a in options):
                        if c != 3 or (v.K6 & ~common & ~link):
                            raise ValueError(('Bad mixed pair', c, link, b, x))
                        remaining += 1
        print('Common terminals, bad pairs, tested, retained',
              c, len(bad), tested, remaining)
    print('PASS')


if __name__ == '__main__':
    run()
