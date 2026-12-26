"""Two intersecting units at a star leaf. Test the exact obstruction."""
from itertools import combinations, product


def edges(vs):
    return frozenset(frozenset(e) for e in combinations(vs, 2))


def edge(i, j):
    return frozenset((i, j))


def options(n, root):
    # 0 is the leaf, 1 the center, other vertices are private.
    vs = (0, 1, *range(root, root+n-2))
    faces = [edges(f) for f in combinations(vs, 3)]
    packs = (faces if n == 4 else
             [a | b for a, b in combinations(faces, 2) if a.isdisjoint(b)])
    for old in packs:
        if edge(0, root) not in old or edge(1, root) in old or edge(0, 1) in old:
            continue
        conflicts = [None]+[e for e in edges(vs)-old if root in e]
        for e in conflicts:
            yield e == edge(root, 1), [p for p in packs
                                       if edge(0, root) not in p and e not in p]


def check(n, m):
    total = fail = 0
    for (left, P), (right, Q) in product(options(n, 2), options(m, 5)):
        total += 1
        blocked = not any(p.isdisjoint(q) for p, q in product(P, Q))
        assert blocked == (left and right)
        fail += blocked
    print(n, m, total, fail)
    return total, fail


if __name__ == '__main__':
    assert [check(n, m) for n, m in product([4, 5], repeat=2)] == [
        (4, 1), (12, 2), (12, 2), (36, 4)]
