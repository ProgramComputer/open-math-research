"""Check the two small links and the three length-four reductions."""
from functools import lru_cache

DIRECT = [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6),
          (2, 6), (2, 7), (3, 6), (3, 7), (4, 7), (5, 7)]


def graph(ends, long_pair=None):
    edges = set(DIRECT)
    n = 8
    for x, y in ends:
        count = 3 if (x, y) == long_pair else 1
        path = [x] + list(range(n, n + count)) + [y]
        n += count
        edges.update(tuple(sorted(e)) for e in zip(path, path[1:]))
    return frozenset(edges)


def matchings(edges):
    if not edges:
        yield frozenset()
        return
    x = min(min(e) for e in edges)
    yield from matchings(frozenset(e for e in edges if x not in e))
    for e in edges:
        if x in e:
            rest = frozenset(f for f in edges if set(e).isdisjoint(f))
            for tail in matchings(rest):
                yield tail | {e}


@lru_cache(None)
def cover(edges):
    if not edges:
        return 0
    return 1 + min(cover(frozenset(f for f in edges if u not in f))
                   for u in min(edges))


def check_short(links):
    edges = graph(links)
    checked = 0
    for m in matchings(edges):
        if not m:
            continue
        checked += 1
        endpoints = set().union(*m)
        required = frozenset(e for e in edges - m if endpoints.intersection(e))
        assert cover(required) > len(m)
    print('Short paths', links, 'nonempty matchings excluded', checked)


def check_long(links, pair, matching, vertices):
    edges = graph(links, pair)
    m = {tuple(sorted(e)) for e in matching}
    assert m <= edges and len(set().union(*m)) == 2 * len(m)
    assert len(vertices) <= len(m)
    assert all(vertices.intersection(e) for e in edges - m)
    print('Length four', links, 'at', pair, 'certificate passes')


single = [(2, 3)]
triple = [(0, 1), (2, 3), (4, 5)]
check_short(single)
check_short(triple)
check_long(single, (2, 3),
           [(9, 10), (6, 2), (4, 0), (5, 1), (7, 3)], {1, 0, 3, 7, 8})
check_long(triple, (2, 3),
           [(6, 2), (4, 0), (10, 11), (8, 1), (12, 5), (7, 3)],
           {4, 0, 1, 3, 7, 9})
check_long(triple, (0, 1),
           [(4, 0), (6, 1), (8, 9), (7, 2), (12, 5), (11, 3)],
           {4, 5, 0, 2, 3, 10})
