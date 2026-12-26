"""Independent exhaustive check of the finite choices in heavy.md, §§3–6.

Use Python 3.10 or later. No producer files, input data or packages are needed.
"""

from collections import Counter
from itertools import combinations, permutations, product


def subsets(items, limit=None):
    items = tuple(items)
    for k in range(1 + (len(items) if limit is None else min(limit, len(items)))):
        yield from combinations(items, k)


def pairs(items):
    return set(combinations(sorted(items), 2))


def triangle_free_graphs(n):
    forbidden = [pairs(t) for t in combinations(range(n), 3)]
    for edges in subsets(pairs(range(n))):
        graph = set(edges)
        if not any(t <= graph for t in forbidden):
            yield graph


def check_spokes():
    # R here denotes the independent vertices of B whose u-spokes were omitted.
    # Vertex 4 represents u. To buy two spokes at v1 is to cover this link
    # by two vertices. Taking all subsets of B also covers B with a point
    # outside N(u), for which that point would be ineligible for R.
    total = exceptions = 0
    for graph in triangle_free_graphs(4):
        missed = []
        for R in subsets(range(4)):
            if pairs(R) & graph:
                continue
            total += 1
            link = graph | {(x, 4) for x in R}
            if not any(all(set(e) & set(c) for e in link)
                       for c in combinations(range(5), 2)):
                missed.append(R)
        if missed:
            degrees = [sum(x in e for e in graph) for x in range(4)]
            assert sorted(degrees) == [1, 1, 2, 2]
            assert missed == [tuple(i for i in range(4) if degrees[i] == 1)]
            exceptions += 1
    print('Local spoke tests', total, 'exceptional paths', exceptions)

    # Minimize the guaranteed savings over all triangle-free eligible graphs.
    # For s = 1, an adversary can forbid at most one nonedge.
    savings = {}
    for e in range(7):
        free = min(len(pairs(range(e)) - graph) for graph in triangle_free_graphs(e))
        for s in (0, 1):
            savings[e, s] = 2 if free > s else min(1, e)
    for s in (0, 1):
        print('Savings with', s, 'extra center', *(savings[e, s] for e in range(7)))
    return savings


def path_options(length):
    # Index path vertices from 0 to length and edges by their left endpoints.
    # Enumerate matchings saturating every internal vertex. Test the bill
    # directly by covering unmatched edges with no endpoint on the boundary.
    options = set()
    for matching in subsets(range(length)):
        touched = [v for i in matching for v in (i, i + 1)]
        if len(set(touched)) != len(touched) or set(range(1, length)) - set(touched):
            continue
        unpaid = set(range(length)) - set(matching)
        required = (0 in unpaid, length - 1 in unpaid)
        interior = unpaid - {0, length - 1}
        assert len({v for i in interior for v in (i, i + 1)}) == 2 * len(interior)
        assert len(matching) - len(interior) == 1
        options.add((0 in touched, length in touched, *required))
    return options


def check_paths():
    options = [path_options(2), path_options(3)]
    assert all(len(o) == 2 for o in options)
    for length in range(4, 15):
        assert path_options(length) == options[length % 2]
    print('Saturated path matchings checked for lengths 2 through 14')
    return options


def is_forest(graph):
    # Strip leaves, including leaves of components separate from the rest.
    left = set(graph)
    while left:
        degrees = Counter(v for e in left for v in e)
        smaller = {e for e in left if min(degrees[x] for x in e) > 1}
        if len(smaller) == len(left):
            return False
        left = smaller
    return True


def neighbors(graph, n):
    # Generate ordered lists of all possible A_i in this direct graph.
    # Each candidate clique of size four occurs just once.
    yield ()
    allowed = []
    for a in subsets(range(n)):
        if len(a) in (3, 4) and len(pairs(a) - graph) <= len(a) - 3:
            allowed.append(a)
            yield (a,)
    for a, b in product(allowed, repeat=2):
        common = 1 + len(set(a) & set(b))  # u is always common
        if common < 3 or (common == 3 and len(a) == len(b) == 4
                          and pairs(a) | pairs(b) <= graph):
            yield a, b


def signature(n, m, used):
    # One bit per (number of extra direct triangles, used vertices in A).
    return 1 << ((m << n) + sum(1 << v for v in used if v < n))


def direct_packings(n, graph, groups):
    # Enumerate all direct matchings, including the empty matching, before
    # choosing uv1x and v1yz. Vertex n stands for v2 if present.
    edges = set(graph)
    if len(groups) == 2:
        edges.update((i, n) for i in groups[1])
    possible = 0
    for matching in subsets(edges, 3):
        used = set(v for edge in matching for v in edge)
        if len(used) != 2 * len(matching):
            continue
        if not groups:
            possible |= signature(n, len(matching), used)
            continue
        for x in set(groups[0]) - used:
            # With a triple we can always put p1 in yz. For four points
            # some direct edge must survive removal of x and the matching.
            if len(groups[0]) == 4:
                choices = pairs(set(groups[0]) - {x}) & graph
                if not choices - set(matching):
                    continue
            possible |= signature(n, len(matching), used | {x})
    return possible


def test_endpoint_choice():
    # In this example the endpoint shared by the two triples is a bad
    # choice of matched endpoint for the even path from 0 to 1.
    groups = ((0, 1, 2), (0, 3, 4))
    graph = pairs(groups[0]) | pairs(groups[1])
    possible = direct_packings(5, graph, groups)
    maximum = [
        max(m for m in range(4) for subset in subsets(set(range(5)) - {w})
            if possible & signature(5, m, subset))
        for w in (0, 1)
    ]
    assert maximum == [1, 2]
    print('Two-triple example, maximum matching sizes', *maximum)


def direct_cases(n):
    rows = []
    for edge_list in subsets(pairs(range(n))):
        graph = set(edge_list)
        for groups in neighbors(graph, n):
            deg = Counter(v for row in (*groups, *graph) for v in row)
            needed = tuple(max(0, 3 - deg[v]) for v in range(n))
            # Only for comparing counts. The producer allows each of the
            # six "one missing edge" lists to regain that edge.
            multiplicity = 7 if (groups and len(groups[0]) == 4
                                 and pairs(groups[0]) <= graph) else 1
            rows.append((needed, len(groups), direct_packings(n, graph, groups),
                         multiplicity, edge_list, groups))
    return rows


def compatible(n, forest, path_choices, savings):
    # For each simultaneous choice of endpoint incidences, identify the
    # parities it realizes and every direct packing signature it supports.
    bits = {d: [0] * (1 << len(forest)) for d in range(3)}
    choices = [(p, *option) for p in range(2) for option in path_choices[p]]
    for actions in product(choices, repeat=len(forest)):
        used, required = [], set()
        parity = 0
        for i, ((x, y), (p, take_x, take_y, buy_x, buy_y)) in enumerate(zip(forest, actions)):
            parity += p << i
            if take_x:
                used.append(x)
            if take_y:
                used.append(y)
            if buy_x:
                required.add(x)
            if buy_y:
                required.add(y)
        if len(used) != len(set(used)):
            continue
        for d in range(3):
            s = int(d > 0)
            a = n + d - s
            bill = a - savings[a - len(required), s] + 2 * s
            for m in range(a // 2 + 1):
                if len(forest) + m + 3 * s >= bill:
                    for subset in subsets(set(range(n)) - set(used)):
                        bits[d][parity] |= signature(n, m, subset)
    return bits


def verify(n, path_choices, savings):
    direct = direct_cases(n)
    count, normalized = Counter(), Counter()
    forests = 0
    for forest in subsets(pairs(range(n))):
        if not forest or not is_forest(forest):
            continue
        forests += 1
        degree = Counter(v for edge in forest for v in edge)
        masks = compatible(n, forest, path_choices, savings)
        # Canonical labels affect only the diagnostic counts below.
        canonical = tuple(sorted(forest)) == min(
            tuple(sorted(tuple(sorted((p[x], p[y]))) for x, y in forest))
            for p in permutations(range(n)))
        for needed, d, possible, copies, graph, groups in direct:
            if any(degree[v] < need for v, need in enumerate(needed)):
                continue
            for parity, mask in enumerate(masks[d]):
                if not possible & mask:
                    raise AssertionError((n, forest, graph, groups, parity))
            count[d] += len(masks[d])
            if canonical and (d != 2 or groups[0] < groups[1]):
                normalized[d] += copies * len(masks[d])
    print(n, 'vertices,', forests, 'forests, labeled', *(count[d] for d in range(3)),
          'normalized', *(normalized[d] for d in range(3)))
    return sum(count.values()), sum(normalized.values())


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    savings = check_spokes()
    options = check_paths()
    test_endpoint_choice()
    totals = [verify(n, options, savings) for n in range(2, 6)]
    print('Total labeled, normalized', *(sum(col) for col in zip(*totals)))
    print('PASS')
