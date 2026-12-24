"""Small exchange examples. Write each graph as the union of the listed triangles."""
from itertools import combinations
from audit import allpack, analyse, counts


def check(owners, pages, expected, red_survives):
    names = owners + pages
    vertices = sorted(set(''.join(names)))
    edges = {1 << i: set(e) for i, e in enumerate(combinations(vertices, 2))}

    def mask(s):
        return sum(e for e, t in edges.items() if t <= set(s))

    graph = 0
    for t in names:
        graph |= mask(t)
    assert all(mask(q) & graph != mask(q) for q in combinations(vertices, 4))
    ts = [mask(t) for t in combinations(vertices, 3) if mask(t) & graph == mask(t)]
    k = max(len(p) for p, _ in allpack(ts))
    assert k == expected
    pack = tuple(mask(t) for t in owners)
    assert sum(pack).bit_count() == 3 * len(pack)
    print(' '.join(names), 'vertices', len(vertices), 'triangles', len(ts), 'maximum', k)
    if k == len(pack):
        counts.clear()
        analyse(ts, pack, sum(pack), edges)
        assert counts['fully active nonempty'] == 1
        assert counts['red connector'] == 1
        assert counts['blue connector'] == (2 if red_survives else 1)
        assert counts['matching not empty'] == red_survives
        print('specified packing', counts)
    else:
        larger = tuple(map(mask, ['vzw', 'vtu', 'xzb', 'xtd', 'ywu']))
        assert len(larger) == k and set(larger) <= set(ts) and sum(larger).bit_count() == 3*k
    counts.clear()
    for p, b in allpack(ts):
        if len(p) == k:
            analyse(ts, p, b, edges)
    print('all maximum packings', counts)


check(['vzt', 'wzb', 'utd', 'vwu'], ['xzt', 'xzb', 'xtd', 'ywu'], 5, False)
check(['vzt', 'wzb', 'utd', 'uvp'], ['xzt', 'xzb', 'xtd', 'wvp'], 4, False)
check(['vzt', 'wzb', 'utd', 'uvp', 'ybc', 'ywq'], ['xzt', 'xzb', 'xtd', 'wvp', 'xbc', 'vwq'], 6, True)
