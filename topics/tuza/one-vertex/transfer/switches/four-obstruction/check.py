"""Run with Python 3. Check the two small obstructions and the four-copy family."""
from itertools import combinations
from functools import lru_cache


def pairs(vertices):
    return {tuple(sorted(e)) for e in combinations(vertices, 2)}


def triangles(edges):
    vertices = set().union(*edges)
    return {t for t in combinations(sorted(vertices), 3) if pairs(t) <= edges}


def optimize(tris):
    # Split the two exact recursions on a triangle. A packing takes or
    # omits it. A cover takes at least one of its edges.
    ts = sorted(tris, key=lambda t: (max(v[1:] for v in t), t))
    by_edge = {}
    for i, t in enumerate(ts):
        for e in pairs(t):
            by_edge[e] = by_edge.get(e, 0) | 1 << i
    incident = [[by_edge[e] for e in pairs(t)] for t in ts]

    @lru_cache(None)
    def packing(mask):
        if not mask:
            return 0
        i = mask.bit_length() - 1
        a, b, c = incident[i]
        return max(packing(mask ^ (1 << i)), 1 + packing(mask & ~(a | b | c)))

    @lru_cache(None)
    def cover(mask):
        if not mask:
            return 0
        i = mask.bit_length() - 1
        return 1 + min(cover(mask & ~s) for s in incident[i])

    full = (1 << len(ts)) - 1
    return packing(full), cover(full)


def check(copies, pendants, labels):
    def tri(vertices):
        return tuple(sorted(vertices))

    owners, alternatives, extra = [], [], set()
    for i in range(copies):
        b, c, d, e, R, T, V, W = [v+str(i) for v in 'bcdeRTVW']
        owners.extend([('a', b, R), ('a', c, T), ('a', e, V), (b, d, T), (e, d, W)])
        alternatives.extend([('a', b, T), ('a', c, V), ('a', e, W)])
        extra |= pairs(('a', W)) | pairs((c, V))
    for i in range(pendants):
        owners.append(('a', 'h'+str(i), 'R'+str(i+copies)))
    heads = {v for t in owners for v in t[:2]}
    native = set.union(*(pairs(t) for t in owners))
    assert len(native) == 3*len(owners)
    edges = native | extra
    contacts = []
    for i, j in labels:
        R, S = 'R'+str(i), 'R'+str(j)
        edges |= pairs((R, S))
        contacts.append(('a', R, S))
    for a in heads:
        edges |= pairs((a, 'x'))
    tris = triangles(edges)
    assert tris == {tri(t) for t in owners + alternatives + contacts} | {
        tri(('x', a, b)) for a, b, _ in owners}
    k, cost = optimize(tris)
    assert k == len(owners)
    print(f'{k} owners, {len(tris)} triangles, packing {k}, cover {cost}')
    if not pendants:
        assert cost == 22
    return cost


if __name__ == '__main__':
    check(1, 1, [(0, 1)])
    check(1, 2, [(0, 1), (0, 2)])
    check(4, 0, [(0, 1), (1, 2), (2, 3), (3, 0)])
