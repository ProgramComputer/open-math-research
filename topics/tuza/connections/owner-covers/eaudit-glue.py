"""Small overlaps at a consumed unused spoke. Run beside eaudit-local.py.

These are local unit diagrams. No claim that they extend to maximum packings.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import runpy

local = runpy.run_path(str(Path(__file__).with_name('eaudit-local.py')))
maxima, sides = local['maxima'], local['sides']
J, r, t, q, k, d, a, c, b, e = (1 << m for m in range(10))


def check(z, layout, n, u, v, w, glue, stats):
    offset = iter(1 << m for m in range(10, 32))

    def unit(order, *roles):
        assert len(set(roles)) == len(roles)
        return set(roles) | {next(offset) for _ in range(order - len(roles))}

    P = unit(n, J, t, r, q)
    H = unit(u, d, z, a, k if layout == 'same' else c)
    same = layout == 'same'
    if same:
        B = H
    elif layout == 'shared':
        B = unit(v, r, k, a) if z == r else unit(v, r, k, a, z)
    elif layout == 'bare':
        B = {r, k}
    else:
        B = unit(v, r, k)
    E = unit(w, b, e, *glue)
    groups = [P, B, E] if same else [P, B, E, H]
    assert all(len(x & y) <= 2 for x, y in combinations(groups, 2))
    shared = set().union(*(sides(x & y) for x, y in combinations(groups, 2)))
    mandatory = {J | t, r | t, r | k, d | z, b | e}
    assert not shared & mandatory
    old_counts = []
    for g in groups:
        slots = mandatory & sides(g)
        if len(g) == 2:
            old_counts.append(1)
            continue
        allowed = [p for p in maxima(g) if p.isdisjoint(shared | {J | z}) and
                   (bool(p & slots) if g == P else slots <= p)]
        old_counts.append(len(allowed))
    weight = 1
    for m in old_counts:
        weight *= m
    if not weight:
        return

    # Pick P first. At B require avoiding any overlap with P. For B=H
    # both prescribed edges are included in mandatory. Capping P at two
    # edges through J also fixes the identity of the one extra tip q.
    choices = [[p for p in maxima(g) if p.isdisjoint(mandatory)] if len(g) > 2
               else [frozenset()] for g in groups]
    choices[0] = [p for p in choices[0] if
                  {x for x in p if J & x} == {J | r, J | q}]
    choices[1] = [p for p in choices[1] if p.isdisjoint(sides(B & P))]
    assert all(choices)
    stats['diagrams'] += 1
    stats['old packings'] += weight
    stats[layout] += weight
    if z == r:
        stats['z=r'] += weight
    else:
        stats['z=q'] += weight
    for p, b0, e0 in product(*choices[:3]):
        assert p.isdisjoint(b0 | e0) and b0.isdisjoint(e0)
        charged = bool(e0 & sides(H))
        if charged:
            stats['E charged'] += 1
        free = same or any(h.isdisjoint(p | b0 | e0) for h in choices[-1])
        if not free:
            assert charged
            stats['E charge needed with these changes'] += 1
        else:
            stats['compatible changes'] += 1


def run():
    stats = Counter()
    for z, layout in product((r, q), ('bare', 'separate', 'shared', 'same')):
        if layout == 'same' and z != r:
            continue
        sizes = (4, 5)
        for n, u, v, w in product(sizes, sizes,
                                  (0,) if layout in ('same', 'bare') else sizes, sizes):
            glues = [()]
            if z == q:
                glues.extend([(d, c)] if layout == 'shared' else [(a, c), (d, c)])
            for glue in glues:
                check(z, layout, n, u, v, w, glue, stats)
    print(dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    run()
