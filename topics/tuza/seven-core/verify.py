"""Exclusion of degree-seven paths in a minimal violation of Tuza's inequality.

Python 3.10+, standard library.  Run python3 -B verify.py.
Vertices and edges use integer masks. A local ordering of a terminal set
identifies its vertices with the first positions in the edge list.
"""
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations, product


def subsets(n, size):
    return [sum(1 << x for x in t) for t in combinations(range(n), size)]


# A pair i < j has position j*(j-1)/2+i.
edges = [(i, j) for j in range(7) for i in range(j)]
inside = [sum(1 << p for p, (i, j) in enumerate(edges)
              if s >> i & 1 and s >> j & 1) for s in range(128)]
K5, K6, K7 = inside[31], inside[63], inside[127]


def pair(i, j):
    return inside[(1 << i) | (1 << j)]


def matchings(n, m):
    return [sum(pair(x, y) for x, y in p)
            for p in combinations(combinations(range(n), 2), m)
            if len(set().union(*p)) == 2*m]


def triangles(n):
    return [inside[s] for s in subsets(n, 3)]


def triangle_free_masks(n):
    tris = triangles(n)
    for f in range(inside[(1 << n)-1]+1):
        if all(e & ~f for e in tris):
            yield f


def independent(f, n, d):
    return [s for s in subsets(n, d) if not inside[s] & f]


def induced(f, order):
    """Graph f in the new order. The ordered vertices may be a subset."""
    return sum(1 << i for i, (u, v) in enumerate(edges)
               if v < len(order) and f & pair(order[u], order[v]))


def orbit(f, c):
    """Relabel the first c and last 6-c terminals independently."""
    for a, b in product(permutations(range(c)), permutations(range(c, 6))):
        yield induced(f, a + b)


def rooted_links(c):
    """Root 6, whose c neighbors are 0,...,c-1. Return terminal edges."""
    seen = set()
    for f in range(K6+1):
        if f not in seen:
            seen.update(orbit(f, c))
            if survives_single(f | (((1 << c)-1) << 15)):
                yield f


endpoint_tests = []
for m in range(1, 4):
    for matching in matchings(7, m):
        touched = sum((1 << x) + (1 << y) for i, (x, y) in enumerate(edges)
                      if matching >> i & 1)
        lost = K7 & ~inside[127 ^ touched] & ~matching
        endpoint_tests.append((matching, [lost & inside[127 ^ s]
                                          for s in subsets(7, m)]))


# A triangle-free seven-link with no independent four-set can be an
# obstruction. Mark all graphs containing such an obstruction.
def single_table():
    a = bytearray(K7 + 1)
    four = [inside[s] for s in subsets(7, 4)]
    for f in triangle_free_masks(7):
        if all(f & e for e in four):
            a[f] = 1
    print('Single-center residual obstructions', sum(a))
    # Upward closure via set union on increasingly large bit blocks.
    for i in range(21):
        d = 1 << i
        for j in range(d, K7+1, 2*d):
            for k in range(j, j+d):
                if a[k-d]:
                    a[k] = 1
    return a


def survives_single(f):
    if any((f & ~inside[127 ^ (1 << v)]).bit_count() < 2 for v in range(7)):
        return False
    for matching, tests in endpoint_tests:
        if matching & ~f:
            continue
        if any(not f & t for t in tests):
            return False
        if matching.bit_count() == 3 and not contains_bad[f ^ matching]:
            return False
    return True


# Complementary spoke sets. After optionally paying terminal edges, each
# vertex subset kept at a center must be independent. Keeping a common
# terminal at both centers costs the edge between the centers.
A3, A4 = subsets(6, 3), subsets(6, 4)
hard6 = {f: independent(f, 6, 3) for f in triangle_free_masks(6)
         if all(inside[s] & f for s in A4)}


def pair_saving(a, b, c):
    common = (1 << c)-1
    shared = inside[common] & a
    # The cost bound is six. It suffices to keep 6 + paid terminals
    # + (central edge needed) spokes.
    paid = [1 << e for e in range(15) if shared >> e & 1]
    for cost in (1, 2):
        for p in combinations(paid, cost):
            x, y = a & ~sum(p), b & ~sum(p)
            for i in A3 + A4:
                if inside[i] & x:
                    continue
                for j in A3 + A4:
                    if inside[j] & y:
                        continue
                    kept = i.bit_count() + j.bit_count()
                    if kept >= 6 + cost + bool(i & j & common):
                        return True
    return False


def minimal_bad_pairs(c):
    """Return pairs of residuals not handled by the two-center test.

    A four-set on either side wins with the other side's triple and the
    central edge. Otherwise the two independent triples must always meet.
    """
    common = (1 << c)-1
    groups = defaultdict(lambda: defaultdict(list))
    for f, triples in hard6.items():
        signature = frozenset(s & common for s in triples)
        groups[f & inside[common]][signature].append(f)
    bad = []
    for group in groups.values():
        for p, q in product(group, repeat=2):
            if all(i & j for i in p for j in q):
                bad.extend(product(group[p], group[q]))
    out = []
    for x, y in sorted(bad, key=lambda p: p[0].bit_count()+p[1].bit_count()):
        if any(not i & ~x and not j & ~y for i, j in out):
            continue
        if not pair_saving(x, y, c):
            out.append((x, y))
    return out


perfect = matchings(6, 3)


def pair_packs(a, b, c):
    common = inside[(1 << c)-1]
    # With the central edge packed on r, two more triangles at each
    # center. Otherwise three at each. Either has budget six.
    for mask in [K6] + [inside[63 ^ (1 << r)] for r in range(c)]:
        for x in perfect:
            x &= mask
            if x & ~a:
                continue
            for y in perfect:
                y &= mask
                if y & ~b or x & y & common:
                    continue
                yield a & ~(x | (y & common)), b & ~(y | (x & common))


def pair_list(c):
    bad = minimal_bad_pairs(c)

    @cache
    def occurrences(f, side):
        return sum(1 << i for i, p in enumerate(bad) if not p[side] & ~f)

    left = list(rooted_links(c))
    common = inside[(1 << c)-1]
    right = set()
    for b in left:
        # The right-hand common labels are free, including when the
        # left-hand labels have already been fixed.
        for p in permutations(range(c)):
            right.add(induced(b, p + tuple(range(c, 6))))
    survivors = []
    tested = 0
    for a, b in product(left, sorted(right)):
        if (a ^ b) & common:
            continue
        tested += 1
        if all(occurrences(x, 0) & occurrences(y, 1)
               for x, y in pair_packs(a, b, c)):
            survivors.append((a, b))
    print('Root degree, links, residual pairs, tests, survivors',
          c, len(left), len(bad), tested, len(survivors))
    return left, survivors


@cache
def private_normal(f, c):
    return min(induced(f, tuple(range(c))+p)
               for p in permutations(range(c, 6)))


def attachments(c, survivors):
    records = defaultdict(set)
    for left, right in survivors:
        # Each record is oriented. Pair testing runs in both directions.
        for a, b in ((left, right), (right, left)):
            for p in permutations(range(c)):
                order = p + tuple(range(c, 6))
                records[private_normal(induced(a, order), c)].add(
                    private_normal(induced(b, order), c))
    return records


def neighbors(f, r):
    return [i for i in range(7) if i != r and f & pair(i, r)]


def extensions(f, r, order=None):
    common = neighbors(f, r) if order is None else order
    others = [i for i in range(7) if i != r and i not in common]
    c = len(common)
    a = private_normal(induced(f, tuple(common)+tuple(others)), c)
    return possible[c].get(a, set())


@cache
def normal_marked(f):
    # The two marked neighbors are positions 5 and 6.
    return min(induced(f, p+q) for p, q in
               product(permutations(range(5)), [(5, 6), (6, 5)]))


def two_positions(links):
    result = set()
    for c, group in links.items():
        for a in group:
            f = a | (((1 << c)-1) << 15)
            candidates = [i for i in range(7) if extensions(f, i)]
            for r, s in combinations(candidates, 2):
                order = [i for i in range(7) if i not in (r, s)]+[r, s]
                result.add(normal_marked(induced(f, order)))
    return result


def shape(c, adjacent, missing):
    # Common positions 0 through c-1 at one end of the path, and
    # their reversals at the other. In the triangle c=2, not counting
    # the other marked position.
    graph = K5
    if missing >= 1:
        graph ^= pair(0, 1)
    if missing >= 2:
        graph ^= pair(3, 4)
    for i in range(c):
        graph |= pair(5, i) | pair(6, 4-i)
    if adjacent:
        graph |= pair(5, 6)
    return graph


# Path profiles. The center has 5 terminals and each leaf has 6.
reverse5 = tuple(reversed(range(5)))


@cache
def blocked(c, leaf, common, second):
    """One signature for each possible triangle-free leaf remainder.

    The i-th bit says keeping center subset i requires paying the central
    edge to this leaf. A leaf with an independent four-set never costs
    more than three, even when we always pay its central edge.
    """
    full = inside[(1 << c)-1]
    results = {0}
    for f, triples in hard6.items():
        if f & ~leaf or (f ^ common) & full:
            continue
        contacts = set()
        for t in triples:
            p = t & ((1 << c)-1)
            if second:
                p = sum(1 << (4-j) for j in range(c) if p >> j & 1)
            contacts.add(p)
        results.add(sum(1 << i for i in range(32)
                        if all(i & p for p in contacts)))
    # A superset of blocked positions is at least as restrictive.
    return [x for x in results if not any(x != y and x & ~y == 0
                                          for y in results)]


residual5 = list(triangle_free_masks(5))


@cache
def path_cover(c, middle, left, right):
    full = inside[(1 << c)-1]
    for f in residual5:
        if f & ~middle:
            continue
        if independent(f, 5, 4):
            continue
        pairs = sum(1 << s for s in independent(f, 5, 2))
        triples = sum(1 << s for s in independent(f, 5, 3))
        x = blocked(c, left, f & full, False)
        y = blocked(c, right, induced(f, reverse5) & full, True)
        for i, j in product(x, y):
            # Keeping two center spokes pays no central edge.
            # Keeping three can pay either central edge.
            if not pairs & ~(i | j) and not triples & ~(i & j):
                return False
    return True


def overlaps(c):
    # Labels for terminals of the right leaf. Every partial identification
    # of the two private sets of size 6-c is allowed.
    p = tuple(range(c, 6))
    for r in range(len(p)+1):
        for xs, ys in product(combinations(p, r), permutations(p, r)):
            shared = {x: y+5-c for x, y in zip(xs, ys)}
            yield reverse5[:c] + tuple(shared.get(i, i+6) for i in p)


def terminal_edges(f, labels):
    return {frozenset((labels[u], labels[v])) for k, (u, v) in enumerate(edges)
            if f >> k & 1}


def path_check(c, middle, left, right):
    common = inside[(1 << c)-1]
    unhandled = set(overlaps(c))
    start = len(unhandled)
    # One central triangle on the left. The second central edge can
    # either be left unpacked or packed on a distinct terminal.
    for x, y in product(range(c), range(-1, c)):
        if x == 4-y:
            continue
        available = 31 ^ (1 << x)
        if y >= 0:
            available ^= 1 << (4-y)
        m = available.bit_count()//2
        center_options = [z for z in matchings(5, m) if not z & ~middle
                          and not z & ~inside[available]]
        for a, b in product(perfect, repeat=2):
            a &= inside[63 ^ (1 << x)]
            if y >= 0:
                b &= inside[63 ^ (1 << y)]
            if a & ~left or b & ~right:
                continue
            for z in center_options:
                if z & (a & common) or z & induced(b & common, reverse5):
                    continue
                remaining = middle & ~(z | (a & common) |
                                       induced(b & common, reverse5))
                if not path_cover(c, remaining, left ^ a, right ^ b):
                    continue
                # This cover bound works even when we ignore the other
                # leaf's extra deletions on coincident private terminals.
                packed = terminal_edges(a, tuple(range(c)) + tuple(range(5, 11-c)))
                unhandled = {p for p in unhandled if packed & terminal_edges(b, p)}
                if not unhandled:
                    return start
    raise ValueError(('Unresolved path', c, middle, left, right, unhandled))


def path_cases():
    for c, m in ((3, 0), (3, 1), (3, 2), (4, 0)):
        f = shape(c, False, m)
        left = extensions(f, 5, list(range(c)))
        right = extensions(f, 6, list(reverse5[:c]))
        count = sum(path_check(c, f & K5, a, b) for a, b in product(left, right))
        print('Path degree, missing pairs, left, right, overlaps',
              c, m, len(left), len(right), count)


# Triangle profiles. The five terminals at a center are in cyclic order
# (previous shared pair, next shared pair, private vertex).
@cache
def choices(f):
    return [s for s in range(32) if not f & inside[s] and
            all(f & inside[s | (1 << i)] for i in range(5) if not s >> i & 1)]


def triangle_wins(a, b, c, paid=0):
    for i, j, k in product(choices(a), choices(b), choices(c)):
        clashes = (bool(i >> 2 & j & 3) + bool(j >> 2 & k & 3)
                   + bool(k >> 2 & i & 3))
        if i.bit_count() + j.bit_count() + k.bit_count() >= 7 + paid + max(1, clashes):
            return True
    return False


def triangle_check(shared, matched):
    masks = []
    for i in range(3):
        allowed = K5 ^ matched[i]
        if not shared >> i & 1:
            allowed &= ~pair(2, 3)
        if not shared >> ((i-1) % 3) & 1:
            allowed &= ~pair(0, 1)
        masks.append([f for f in residual5 if not f & ~allowed])
    count = 0
    for a, b, c in product(*masks):
        if any(bool(x & pair(2, 3)) != bool(y & pair(0, 1))
               for x, y in ((a, b), (b, c), (c, a))):
            continue
        if any(a & pair(i, j+2) and b & pair(j, k+2) and c & pair(k, i+2)
               for i, j, k in product(range(2), repeat=3)):
            continue
        count += 1
        if triangle_wins(a, b, c):
            continue
        # At most one shared edge remains. Pay for it at both endpoints
        # with a single terminal edge, then check spoke choices again.
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            if x & pair(2, 3) and triangle_wins(
                    x ^ pair(2, 3), y ^ pair(0, 1), z, 1):
                break
        else:
            raise ValueError(('Unresolved triangle', shared, a, b, c))
    print('Triangle allowed shared pairs, residual triples', shared, count)


def main():
    global contains_bad, possible
    contains_bad = single_table()
    checks = {c: pair_list(c) for c in range(2, 7)}
    possible = {c: attachments(c, records) for c, (_, records) in checks.items()}
    actual = two_positions({c: left for c, (left, _) in checks.items()})
    expected = {normal_marked(shape(c, adjacent, m))
                for c, adjacent, n in [(2, True, 3), (3, False, 3), (4, False, 1)]
                for m in range(n)}
    if actual != expected:
        raise ValueError(('Unexpected shapes', actual ^ expected))
    print('Double-neighbor patterns', len(actual))
    path_cases()
    cross = pair(0, 2) | pair(1, 3)
    # At most one shared pair present. Permute the centers so it is first.
    triangle_check(1, [cross]*3)
    # Two or three shared pairs present. Match the first two at the
    # outer centers. Their edges disappear from both terminal views.
    triangle_check(7, [pair(2, 3) | pair(0, 4), cross, pair(0, 1) | pair(2, 4)])
    print('PASS')


if __name__ == '__main__':
    main()
