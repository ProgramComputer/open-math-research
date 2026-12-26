"""Independent finite audit for two-equality.md. Run Python 3.10+ without -O."""
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Enable assertions")

z = 7
base = tuple(range(z))
vertices = base + (z,)
E = [[0] * 8 for _ in vertices]
edges = list(combinations(vertices, 2))
for j, (u, v) in enumerate(edges):
    E[u][v] = E[v][u] = 1 << j
star = list(map(sum, E))
spokes = [sum(E[i][z] for i in base if m >> i & 1) for m in range(128)]
triples = list(combinations(vertices, 3))
triangle_edges = [tuple(E[u][v] for u, v in combinations(t, 2)) for t in triples]
triangle_mask = list(map(sum, triangle_edges))
by_edge = {1 << j: sum(1 << i for i, t in enumerate(triangle_mask) if t >> j & 1)
           for j in range(len(edges))}
conflict = [by_edge[a] | by_edge[b] | by_edge[c] for a, b, c in triangle_edges]
on_four = [
    {sum(1 << j for j, a in enumerate(triples) if set(a) <= set(t) | {v})
     for v in vertices if v not in t}
    for t in triples
]


def bits(n):
    while n:
        low = n & -n
        yield low.bit_length() - 1
        n ^= low


def bases():
    # Inductively add one vertex in every way. Sorting by degree then
    # minimizing the mask over all within-degree permutations is canonical.
    reps = {0}
    for v in base:
        new = set()
        for g in reps:
            for mask in range(1 << v):
                h = g | sum(E[v][i] for i in bits(mask))
                blocks = defaultdict(list)
                for x in range(v + 1):
                    blocks[(h & star[x]).bit_count()].append(x)
                pairs = [edges[j] for j in bits(h)]
                forms = []
                for parts in product(*(permutations(blocks[d]) for d in sorted(blocks))):
                    order = sum(parts, ())
                    rank = {x: i for i, x in enumerate(order)}
                    forms.append(sum(E[rank[u]][rank[w]] for u, w in pairs))
                new.add(min(forms))
        reps = new
        assert len(reps) == [1, 2, 4, 11, 34, 156, 1044][v]
    return sorted(reps)


def neighbors(g, v):
    return tuple(a for a in base if g & E[v][a])


def bipartite(g, ns):
    # Try every binary partition, fixing the color of the last vertex.
    pairs = [(i, j) for i, j in combinations(range(len(ns)), 2) if g & E[ns[i]][ns[j]]]
    return not pairs or any(
        all(((m >> i) ^ (m >> j)) & 1 for i, j in pairs)
        for m in range(1 << (len(ns) - 1))
    )


@lru_cache(maxsize=100000)
def triangles(g):
    return sum(1 << i for i, t in enumerate(triangle_mask) if g & t == t)


@cache
def condition(b):
    bad = {v for v in base if not bipartite(b, neighbors(b, v))}
    return all(len(bad.intersection(triples[i])) <= 1 for i in bits(triangles(b))), bad


def case(b):
    if condition(b)[0]:
        return 0
    if any(condition(b ^ (1 << i))[0] for i in bits(b)):
        return 1
    if any(condition(b ^ triangle_mask[i])[0] for i in bits(triangles(b))):
        return 2
    return 3


@lru_cache(maxsize=150000)
def pack(family):
    if not family:
        return 0
    # Independent sets in the graph on triangles sharing an edge.
    x = family & -family
    return max(pack(family ^ x), 1 + pack(family & ~conflict[x.bit_length() - 1]))


@lru_cache(maxsize=150000)
def cover(family):
    if not family:
        return 0
    i = (family & -family).bit_length() - 1
    return 1 + min(cover(family & ~by_edge[e]) for e in triangle_edges[i])


def nu(g):
    return pack(triangles(g))


def tau(g):
    return cover(triangles(g))


def classified(g):
    family = triangles(g)
    # In a K4 the closed conflict neighborhood of any triangle consists
    # of exactly the four triples on those vertices. The converse follows
    # by applying this test at all four triples.
    return all(family & conflict[i] in on_four[i] for i in bits(family))


def perfect(g, ns):
    if not ns:
        yield ()
    elif len(ns) % 2 == 0:
        u, *others = ns
        for v in others:
            if g & E[u][v]:
                for rest in perfect(g, tuple(w for w in others if w != v)):
                    yield ((u, v),) + rest


def missing(g, bad, counts):
    # Freshly bipartite vertices can still carry inherited inactive labels.
    # A label assignment is possible iff bad vertices and all those lacking
    # a spoke form an independent set. Take all other vertices active.
    neg = {v for v in base if not g & E[v][z]}
    if not neg or any(g & E[u][v] for u, v in combinations(bad | neg, 2)):
        return
    if not tau(g) or tau(g) % 2:
        return
    k = tau(g) // 2
    for t in neg:
        for y in neighbors(g, t):
            r = g ^ E[t][y]
            if tau(r) != 2*k - 1 or nu(r) != k or nu(g ^ E[y][z]) > k:
                continue
            counts['negative exchanges'] += 1
            assert classified(g & ~star[y]) and nu(g & ~star[y]) == k-1
            assert not any(t in triples[i] for i in bits(triangles(g & ~star[y])))
            at_y = [triples[i] for i in bits(triangles(g & ~star[z])) if y in triples[i]]
            assert at_y and all(t in tri for tri in at_y)


def cone(b, bad, counts):
    g = b | star[z]
    for y in base:
        for t in neighbors(b, y):
            # Test the last two packing and cover conditions with u=y, w=t.
            q = nu(g ^ E[y][z])
            if tau(g) >= 2*q+1 and nu(g ^ E[t][z] ^ E[y][t]) <= q:
                counts['two packing tests'] += 1
                assert neighbors(b, y) == (t,) and neighbors(b, t) == (y,)
                assert classified(g ^ E[y][t]) and nu(g ^ E[y][t]) == q
            if y in bad:
                continue
            # Test each opposite-spoke replacement under its local sufficient
            # assumptions, without assuming a minimal counterexample exists.
            r = g ^ E[y][t]
            for matching in perfect(b, neighbors(r, y)):
                rem = (g & ~star[y]) ^ sum(E[u][v] for u, v in matching)
                h = nu(rem)
                for a, c in matching:
                    for w, u in [(a, c), (c, a)]:
                        if not b & E[w][t]:
                            continue
                        if classified(rem):
                            counts['classified switch'] += 1
                            if len(matching) > 1:
                                counts['classified with other matched edges'] += 1
                            assert nu(rem ^ E[w][t] ^ E[t][z] ^ E[u][z]) == h
                            assert nu(g ^ E[t][z]) >= h+len(matching)+1
                        elif len(matching) == 1 and tau(rem) == 2*h-1 and not neighbors(rem, u):
                            if tau(rem ^ E[t][z]) < tau(rem):
                                counts['opposite spoke payable'] += 1
                                assert tau(g) <= tau(rem)+2
                            else:
                                counts['opposite spoke avoidance'] += 1
                                assert nu(rem ^ E[t][z] ^ E[w][t]) == h
                                assert nu(g ^ E[t][z]) >= h+2


def audit():
    counts = Counter()
    for b in bases():
        category = case(b)
        counts['base category ' + str(category)] += 1
        if category == 3:
            continue
        bad = condition(b)[1]
        for sp in spokes:
            g = b | sp
            assert tau(g) <= 2 * nu(g), (g, category)
            if category:
                continue
            assert (tau(g) == 2 * nu(g)) == classified(g), g
            counts['equality'] += tau(g) == 2 * nu(g)
            if bad:
                counts['nonlocal'] += 1
                counts['nonlocal equality'] += tau(g) == 2 * nu(g)
            missing(g, bad, counts)
        if not category:
            cone(b, bad, counts)
    for key in sorted(counts):
        print(key, counts[key])
    print('PASS')


if __name__ == '__main__':
    audit()
