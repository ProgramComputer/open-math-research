"""Finite comparisons for the four-label step and the end of the cycle."""
from itertools import chain, combinations, permutations, product


def pairs(points):
    return {frozenset(e) for e in combinations(points, 2)}


def support_count(missing):
    labels = set('1234')
    all_pairs = pairs(labels) - ({frozenset('23')} if missing else set())
    types = [{e} for e in all_pairs]
    types.extend(pairs(t) for t in combinations(labels, 3) if pairs(t) <= all_pairs)
    books = [({e, frozenset(labels-e)} & all_pairs) for e in all_pairs if '1' in e]
    assert set.union(*books) == all_pairs
    total = 0
    for amounts in product(range(3), repeat=len(types)):
        hits = {e: set() for e in all_pairs}
        for i, (n, family) in enumerate(zip(amounts, types)):
            for e in family:
                hits[e].update((i, t) for t in range(n))
        if not all(hits.values()):
            continue
        if any(any(len(set(choice)) == 3 for choice in product(*inc))
               for v in labels
               for inc in [[hits[e] for e in all_pairs if v in e]] if len(inc) == 3):
            continue
        total += 1
        good = set()
        for e in all_pairs:
            for i in e:
                rest = [f for f in all_pairs if i in f and f != e]
                if len(rest) != 2:
                    continue
                for t, u in product(*(hits[f] for f in rest)):
                    if t != u:
                        assert hits[e] <= {t, u}
                        good.add(e)
        assert any(book <= good for book in books)
    return total


def cycle_end():
    # Choose R0, its incoming page and the starting switch independently.
    vs = set(range(5))
    triangles = [pairs(t) for t in combinations(vs, 3)]
    count = 0
    for R, P, A in permutations(triangles, 3):
        if not (R & P and P & A and A & R) or R & P & A:
            continue
        y, = R & P
        b, = A & R
        g, = P & A
        x, = R - {y, b}
        prev, = P - {y, g}
        free, = A - {b, g}
        U = {x, prev, free}
        assert U in triangles
        apices = set(chain.from_iterable(P | U)) - set(prev)
        assert apices == set(b)
        count += 1
    return count


if __name__ == '__main__':
    counts = support_count(True), support_count(False), cycle_end()
    print("Five pairs, six pairs, ordered closing configurations", counts)
    assert counts == (9, 12, 120)
