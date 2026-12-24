"""Small independent instances and exhaustive one-unit requests for deficit.md."""
from functools import cache
from itertools import combinations, product


def edges(vertices):
    return frozenset(map(frozenset, combinations(vertices, 2)))


def check_example(name, cliques, owners, exceptions):
    v = sorted(set(''.join(cliques)))
    graph = frozenset.union(*(edges(q) for q in cliques))
    packing = tuple(map(edges, owners))
    p = frozenset.union(*packing)
    assert p <= graph and len(p) == 3 * len(packing)
    triangles = tuple(e for t in combinations(v, 3) if (e := edges(t)) <= graph)

    @cache
    def maximum(family):
        if not family:
            return 0
        head, *rest = family
        leave = maximum(tuple(rest))
        take = 1 + maximum(tuple(t for t in rest if not t & head))
        return max(leave, take)

    @cache
    def minimum(family):
        if not family:
            return 0
        return 1 + min(minimum(tuple(t for t in family if e not in t)) for e in family[0])

    exceptional = set(packing)
    for n in (4, 5):
        for q in combinations(v, n):
            clique = edges(q)
            if clique <= graph:
                members = {t for t in packing if t <= clique}
                if len(members) == n - 3 and len(clique & p) == 3 * (n - 3):
                    exceptional -= members
    assert exceptional == set(map(edges, exceptions))
    k = maximum(triangles)
    assert k == len(packing)
    tau = minimum(triangles)
    print(name, 'vertices', len(v), 'edges', len(graph), 'packing', k, 'cover', tau)
    return tau


def check_unit(vertices, owners):
    graph = edges(vertices)
    packed = frozenset.union(*(edges(t) for t in owners))
    triangles = list(map(edges, combinations(vertices, 3)))
    baseline = 2 * len(owners)
    covers = [set(c) for n in range(baseline, baseline + 2)
              for c in combinations(graph, n) if all(set(c) & t for t in triangles)]
    domains = [[None] + [e for e in packed if x in e] for x in vertices]
    tested = 0
    for requests in product(*domains):
        count = sum(e is not None for e in requests)
        saving = max(sum(e in c for e in requests) + baseline - len(c) for c in covers)
        assert 2 * saving >= count
        tested += 1
    print('unit of order', len(vertices), 'request assignments', tested)


if __name__ == '__main__':
    check_unit('abcd', ['abc'])
    check_unit('abcde', ['abc', 'ade'])
    assert check_example('sharp pair', ['xyzu','xyab','yzcd'],
                         ['xyz','xab','ycd'], ['xab','ycd']) == 5
    assert check_example('forced overlap', ['adfg','befg','vab','vde'],
                         ['adf','bef','vab','vde'], ['vab','vde']) == 5
    assert check_example('three stars', ['vabt','atuw','vade','bvfg','abhi'],
                         ['atu','vab','vde','bfg','ahi'], ['vab','vde','bfg','ahi']) <= 9
