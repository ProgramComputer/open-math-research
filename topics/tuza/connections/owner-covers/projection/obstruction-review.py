"""Independent local checks for the sealed-square packing argument.

Run with Python 3.10+ and assertions enabled. All graphs are built from
undirected edges. A square is specified in cyclic order around its sides.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product


def edge(a, b):
    assert a != b
    return frozenset((a, b))


def clique(vertices):
    return frozenset(edge(*pair) for pair in combinations(vertices, 2))


def sides(square):
    return [edge(a, b) for a, b in zip(square, square[1:] + square[:1])]


def resources(square):
    a, b, c, d = sides(square)
    return (frozenset((a, c)), frozenset((b, d)))


def graph(squares):
    return frozenset().union(*(clique(q) for q in squares))


def triangles(edges):
    vertices = frozenset().union(*edges)
    return {clique(t) for t in combinations(vertices, 3) if clique(t) <= edges}


def exterior(squares, family):
    return {t for t in family if all(t - clique(q) for q in squares)}


def sealed(squares, edges):
    # Each vertex outside q must avoid at least one endpoint of each diagonal.
    vertices = frozenset().union(*edges)
    return all(not {edge(x, a), edge(x, b)} <= edges
               for q in squares for a, b in clique(q) - set(sides(q))
               for x in vertices.difference(q))


def packing_oracle(family):
    """Exact maximum independent set after forbidding specified graph edges."""
    members = tuple(family)
    conflict = [sum(1 << j for j, t in enumerate(members) if s & t)
                for s in members]

    @cache
    def best(mask):
        if mask == 0:
            return 0
        choices = [i for i in range(len(members)) if mask >> i & 1]
        i = max(choices, key=lambda j: (mask & conflict[j]).bit_count())
        if mask & conflict[i] == 1 << i:
            return len(choices)
        return max(best(mask ^ (1 << i)), 1 + best(mask & ~conflict[i]))

    def optimum(blocked):
        return best(sum(1 << i for i, t in enumerate(members) if not t & blocked))

    return optimum


def packing_number(family):
    return packing_oracle(family)(set())


def small_examples():
    # One fixed square and two other labelled vertices, with all optional edges.
    q = (0, 1, 2, 3)
    extra = tuple(clique(range(6)) - clique(q))
    counts = Counter()
    for mask in range(1 << len(extra)):
        edges = clique(q) | {e for j, e in enumerate(extra) if mask >> j & 1}
        if not sealed([q], edges):
            continue
        family = triangles(edges)
        b = packing_number(family)
        outside = packing_number(exterior([q], family))
        counts[b, outside] += 1
        if b == outside:
            assert 22 < 15 * b
    assert sum(counts.values()) == 162
    assert counts == {(1, 0): 46, (2, 1): 92, (2, 2): 8, (3, 2): 16}
    print("Six vertices, fixed square, counts by (maximum, exterior maximum)",
          sorted(counts.items()))


# Label each vertex by (row, missing row). A square for rows i,j
# uses the two vertices in each of those rows which do not miss i or j.
rows = range(4)
node = {(i, j): 4*i + j for i in rows for j in rows if i != j}
row_triangles = {clique(node[i, j] for j in rows if i != j) for i in rows}
crossings = {clique(node[i, j] for i in rows if i != j) for j in rows}


def core():
    squares = []
    for i, j in combinations(rows, 2):
        k, l = sorted(set(rows) - {i, j})
        squares.append((node[i, k], node[i, l], node[j, l], node[j, k]))
    return squares


def check_exceptional_geometry():
    squares = core()
    edges = graph(squares)
    assert len(edges) == 36
    choices = [[q, (q[0], q[1], q[3], q[2])] for q in squares]
    # Two possible matchings of the ends of the opposite owner sides per square.
    valid = [qs for qs in product(*choices) if sealed(qs, edges)]
    assert valid == [tuple(squares)]
    outer = exterior(squares, triangles(edges))
    assert outer == row_triangles | crossings
    assert packing_number(outer) == 8
    assert packing_number(triangles(edges)) == 9

    # Test two contacts on different resources of one crossing triangle.
    # The two unspecified owner tips have distinct fresh labels.
    opposite = {e: next(iter(pair - {e}))
                for q in squares for pair in resources(q) for e in pair}
    counts = Counter()
    for t in crossings:
        for e, f in combinations(t, 2):
            for a, b in product((e, opposite[e]), (f, opposite[f])):
                for i, j, reverse in product(a, b, (0, 1)):
                    if a & b:
                        counts["common owner vertex"] += 1
                        continue
                    new = (i, 16, j, 17) if reverse else (i, 16, 17, j)
                    if clique(new) & edges:
                        counts["common square edge"] += 1
                        continue
                    test = edges | clique(new) | clique(a | {16}) | clique(b | {17})
                    assert not sealed(squares + [new], test)
                    counts["exposed diagonal"] += 1
    assert sum(counts.values()) == 384
    print("Exceptional core, sealed choices 1/64, maxima (9, 8)")
    print("Two contacts on a crossing, rejected by", sorted(counts.items()))


def certify_packing(squares, owners):
    """Turn all sides left over by the specified owners into private pages."""
    edges = graph(squares)
    assert len(edges) == 6 * len(squares)
    used = frozenset().union(*owners)
    assert len(used) == 3 * len(owners)
    contacts = {e for q in squares for e in sides(q)}
    assert used <= contacts
    pages = {clique(e | {k}) for k, e in enumerate(contacts - used, start=100)}
    edges = edges.union(*pages)
    assert sealed(squares, edges)
    family = triangles(edges)
    packing = owners | pages
    assert packing <= exterior(squares, family)
    assert len(frozenset().union(*packing)) == 3 * len(packing)

    # Quarter-units. An owner side gets 2 in the shared square and in
    # its disjoint mate in each core. The four other row pairs get 1.
    # The two sides in a square face always have total weight 4.
    weights = {}
    for index, (a, b, c, d) in enumerate(squares):
        w = 2 if index in (0, 5, 10) else 1
        weights[edge(a, b)] = weights[edge(c, d)] = w
        weights[edge(b, c)] = weights[edge(d, a)] = 4 - w
    for t in pages:
        side, = t & contacts
        weights[next(iter(t - contacts))] = 4 - weights[side]
    assert min(weights.values()) >= 0
    assert all(sum(weights.get(e, 0) for e in t) >= 4 for t in family)
    assert sum(weights.values()) == 4 * len(packing)
    print("Fractional upper bound attained by exterior packing, (p, b)",
          (len(squares), len(packing)))


def nontrivial_examples():
    first = core()
    certify_packing(first, row_triangles)
    # Glue a second core with the complementary pair as its row sides.
    # Its intersection with the first core is exactly the first square.
    q = first[0]
    common = dict(zip(q, q[1:] + q[:1]))
    def rename(v):
        return common.get(v, v + 16)

    second = [tuple(map(rename, sq)) for sq in first]
    assert resources(q) == resources(second[0])[::-1]
    rows2 = {clique(map(rename, frozenset().union(*t))) for t in row_triangles}
    certify_packing(first + second[1:], row_triangles | rows2)


def rigid_experiment():
    """Supplementary check of the one-core independent group experiment."""
    squares = core()
    optimum = packing_oracle(triangles(graph(squares)))
    exits = [e for q in squares for e in resources(q)[1]]
    gains = [optimum({e for i, e in enumerate(exits) if mask >> i & 1}) - 6
             for mask in range(1 << len(exits))]

    # Pair each square with the unique square on the two complementary rows.
    # Within the two pairs of sides, the possible matchings are empty,
    # one of four single links, or one of two complete matchings.
    options = []
    for i in range(3):
        a, b, c, d = (2*i, 2*i + 1, 2*(5-i), 2*(5-i) + 1)
        options.append([(), ((a, c),), ((a, d),), ((b, c),), ((b, d),),
                        ((a, c), (b, d)), ((a, d), (b, c))])
    scores = []
    for assignment in product(*options):
        pairs = sum(assignment, ())
        unmatched = sorted(set(range(12)).difference(*pairs))
        # A singleton is present with probability 1/3. Paired positions
        # give none, the first alone, or the second alone with equal odds.
        factors = [[(0, 2), (1 << i, 1)] for i in unmatched]
        factors += [[(0, 1), (1 << i, 1), (1 << j, 1)] for i, j in pairs]
        def total(depth, mask):
            if depth == len(factors):
                return gains[mask]
            return sum(m * total(depth+1, mask | bit) for bit, m in factors[depth])

        scores.append(Fraction(total(0, 0), 3 ** len(factors)))
    assert len(scores) == 343
    assert min(scores) == scores[0] == Fraction(237706, 177147)
    assert scores.count(scores[0]) == 1
    print("Conditional experiment, 343 matchings, minimum gain", min(scores))


def algebra():
    # Compare coefficients over the independent variables b, p, c, h, w.
    for unit in range(5):
        b, p, c, h, w = [int(i == unit) for i in range(5)]
        z = w + 6*c - p
        u, x = b - 4*c, b - p - c
        g = 3*(x-h) - u
        slack = 16*g + 4*w + 22*h - 2*z - 2*u
        assert 12*b - 17*p == 6*g + w + 18*h - z
        assert 9*b - 12*p == u + 4*g + 12*h
        assert 2*(15*b - 22*p) == slack + 2*(13*h - z)
    print("Linear identities passed on every basis vector")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    algebra()
    small_examples()
    check_exceptional_geometry()
    nontrivial_examples()
    rigid_experiment()
