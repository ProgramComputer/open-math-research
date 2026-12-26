"""Check the local matching and packing claims in star-deletion.md.

Run with Python 3.10+ and assertions enabled. No external packages.
Each graph in the last checks is the actual union of its edge sets.
The matching enumeration allows all remaining edges in the core,
even if the restored vertex need not see both endpoints.
"""
from functools import cache
from itertools import combinations


def edges(*vertices):
    return frozenset(combinations(sorted(vertices), 2))


def pts(graph):
    return {v for e in graph for v in e}


def off(graph, gone):
    return frozenset(e for e in graph if gone.isdisjoint(e))


def triangles(graph):
    return frozenset(edges(*t) for t in combinations(pts(graph), 3)
                     if edges(*t) <= graph)


def matchings(graph):
    yield frozenset()
    if graph:
        v = min(pts(graph))
        for e in sorted(graph):
            if v in e:
                for sub in matchings(off(graph, set(e))):
                    yield sub | {e}
        for sub in matchings(off(graph, {v})):
            if sub:
                yield sub


def cycle(graph):
    for a, b in combinations(pts(graph), 2):
        if sum(edges(a, x) <= graph and edges(b, x) <= graph
               for x in pts(graph) - {a, b}) >= 2:
            return True
    return False


@cache
def nu(ts):
    if not ts:
        return 0
    e = max(set().union(*ts), key=lambda x: sum(x in f for f in ts))
    return max([nu(frozenset(f for f in ts if e not in f))] +
               [1 + nu(frozenset(f for f in ts if f.isdisjoint(t)))
                for t in ts if e in t])


@cache
def tau(ts):
    if not ts:
        return 0
    return 1 + min(tau(frozenset(f for f in ts if e not in f))
                   for e in min(ts, key=sorted))


def cover5(a, b, c, d, e):
    return edges(a, b, c) | edges(d, e)


def verify(name, graph, cover, omit, center, need_cycle, slack):
    ts = triangles(graph)
    h = nu(ts)
    assert len(cover) == tau(ts) == 2*h - slack
    assert all(t & cover for t in ts)
    paid = {u for u in pts(graph) if u != center and edges(u, center) <= cover}
    paid |= {center} | omit
    residual = off(graph - cover, paid)
    assert not triangles(residual)
    if need_cycle:
        assert cycle(residual)
    count = 0
    for matching in matchings(residual):
        count += 1
        # Pay the spokes to the endpoints of this matching in the packing.
        # When the center lies in the core these may be old core edges.
        used = matching | {tuple(sorted([center, u])) for u in pts(matching)}
        assert h == nu(frozenset(t for t in ts if t.isdisjoint(used))), (name, matching)
    print(name, 'nu', h, 'tau', len(cover), 'matchings', count)
    return count


def main():
    n = verify('K5', edges(*range(5)), cover5(0, 1, 2, 3, 4), set(), -1, True, 0)
    n += verify('K5, one vertex omitted', edges(*range(5)),
                cover5(0, 1, 2, 3, 4), {0}, -1, True, 0)
    wheel = frozenset().union(*(edges(5, i, (i+1)%5) for i in range(5)))
    n += verify('wheel', wheel, {(i, 5) for i in (0, 2, 4)}, {5}, -1, False, 1)
    n += verify('missing edge', edges(*range(5)) - {(3, 4)}, edges(0, 1, 2), set(), -1, False, 1)
    twins = edges(*range(5)) | edges(0, 1, 5, 6, 7)
    n += verify('two five-cliques', twins, cover5(0, 1, 2, 3, 4) | cover5(0, 1, 5, 6, 7),
                {0}, -1, True, 1)
    for degree in (2, 3):
        star = edges(*range(4))
        cover = frozenset({(0, 1), (2, 3)})
        for i in range(1, degree + 1):
            a = (0, i, 3*i+1, 3*i+2, 3*i+3)
            star |= edges(*a)
            cover |= cover5(*a)
        for center in ([-1, 3] if degree == 2 else [-1]):
            n += verify(f'star {degree}, center {center}', star, cover, {1}, center, True, 1)
    print('PASS', n, 'matching tests')


if __name__ == '__main__':
    main()
