"""Blind review. Independent search-tree enumeration and two-ball policy audit.

Run python3 reconstruct.py with assertions enabled. Standard library only.
A decision tree is (box, hit subtree, miss subtree). None is a leaf.
All boxes use zero-based indices. No manuscript checker code is imported.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement as multisets, permutations
from math import factorial


@lru_cache(None)
def trees(boxes, k):
    if not boxes or k == 0:
        return (None,)
    return tuple((i, h, m) for i in boxes for h in trees(boxes, k-1)
                 for m in trees(tuple(j for j in boxes if i != j), k))


def play(tree, x, n):
    remaining = list(x)
    opened = [0]*n
    misses = set()
    while tree is not None:
        i, hit, miss = tree
        assert i not in misses
        opened[i] += 1
        if i in remaining:
            remaining.remove(i)
            tree = hit
        else:
            misses.add(i)
            tree = miss
    return tuple(opened), tuple(remaining)


def exhaustive(boxes, k):
    if not boxes or k == 0:
        return None
    return (boxes[0], exhaustive(boxes, k-1), exhaustive(boxes[1:], k))


def audit_trees(n, k):
    """Test the extra-ball correspondence separately for every (x,i)."""
    boxes = tuple(range(n))
    X = list(multisets(boxes, k))
    Y = list(multisets(boxes, k+1))
    profiles = set()
    for tree in trees(boxes, k):
        outcomes = {x: play(tree, x, n) for x in X}
        assert all(not rem for _, rem in outcomes.values())
        profiles.add(tuple(outcomes[x][0] for x in X))
        for y in Y:
            _, tail = play(tree, y, n)
            assert len(tail) == 1
            for i in set(y):
                z = list(y)
                z.remove(i)
                counts = outcomes[tuple(z)][0]
                assert counts[i] - z.count(i) == int(tail[0] != i)
    print(f'n={n}, k={k}: {len(trees(boxes,k))} trees, {len(profiles)} count profiles')
    return X, profiles


def dot(a, b):
    return sum(x*y for x, y in zip(a,b))


def row_law(c, boxes):
    """Get the prefix values by playing the exhaustive-order tree."""
    play_order = exhaustive(boxes, 2)
    mass, cost = 0, 0
    means = []
    for i in boxes:
        for j in boxes:
            if i <= j:
                opened, tail = play(play_order, (i,j), len(c))
                assert not tail
                mass += c[i]*c[j]
                cost += c[i]*c[j]*dot(c, opened)
        means.append(Q(cost, mass))
    return means


def blocks(c, boxes):
    """Use the shortest maximizing prefix repeatedly, without adjacent merges."""
    res = []
    shift = 0
    while boxes:
        means = row_law(c, boxes)
        size = 1 + means.index(max(means))
        res.append((boxes[:size], max(means) + shift))
        shift += sum(c[i] for i in boxes[:size])
        boxes = boxes[size:]
    return res


def last_ball(order):
    return None if not order else (order[0], None, last_ball(order[1:]))


def append_after_misses(tree, box):
    if tree is None:
        return last_ball((box,))
    i, hit, miss = tree
    assert hit is None
    return (i, hit, append_after_misses(miss, box))


def insert(tree, box, delayed, continuation):
    if not delayed:
        return (box, continuation, tree)
    i, hit, miss = tree
    assert i in delayed
    return (i, append_after_misses(hit, box),
            insert(miss, box, delayed - {i}, continuation))


def two_ball_policy(c, boxes):
    """Return the probability of each complete deterministic tree."""
    if len(boxes) == 1:
        return {exhaustive(boxes,2): Q(1)}
    i, old = boxes[0], boxes[1:]
    original = two_ball_policy(c, old)
    level = max(row_law(c, boxes))
    delay = {i: Q(0)}
    for block, price in blocks(c, old):
        for j in block:
            delay[j] = max(Q(0), (price + c[i] - level)/c[i])
    a = c[i]
    T = sum(c[j] for j in boxes)
    t = max(delay.values())
    assert t <= Q(T-a, T+max(T-a,a))
    F = {j: c[j] + (c[j] - a)*delay[j]
         + sum(c[h]*max(delay[j], delay[h]) for h in old) for j in boxes}
    scores = {j: (F[j]-min(F.values()))/(T*(1-t)) for j in boxes}
    assert min(scores.values()) == 0 and max(scores.values()) <= 1
    distribution = defaultdict(Q)
    # A single auxiliary uniform variable chooses how many blocks pass.
    # On immediate inspection use a fresh threshold and a stable partition
    # of a uniform order. This gives independent uniform within-group orders.
    cuts = sorted(set(delay.values()) | {Q(1)})
    for lo, hi in zip(cuts,cuts[1:]):
        delayed = {j for j in boxes if delay[j] > (lo+hi)/2}
        pool = [j for j in boxes if j not in delayed]
        levels = [Q(0), Q(1)] if delayed else sorted(set(scores.values()) | {Q(1)})
        for bot, top in zip(levels,levels[1:]):
            selected = set() if delayed else {j for j in boxes if scores[j] > (bot+top)/2}
            p = (hi-lo)*(top-bot)/factorial(len(pool))
            for order in permutations(pool):
                ranked = sorted(order, key=lambda j: j not in selected)
                after = last_ball(ranked)
                for tree, weight in original.items():
                    distribution[insert(tree, i, delayed, after)] += p*weight
    assert all(x > 0 for x in distribution.values()) and sum(distribution.values()) == 1
    return distribution


def audit_costs(c, X, profiles):
    boxes = tuple(range(len(c)))
    means = row_law(c, boxes)
    # Test all pure Searcher deviations against each prefix Hider law.
    weights = [c[i]*c[j] for i,j in X]
    ends = [sum(i <= r for i,j in X) for r in boxes]
    best = [None]*len(c)
    for profile in profiles:
        outlay = [w*dot(c, counts) for w, counts in zip(weights,profile)]
        for r, end in enumerate(ends):
            num = sum(outlay[:end])
            if best[r] is None or num < best[r]:
                best[r] = num
    assert all(Q(value, sum(weights[:end])) == mean
               for value, end, mean in zip(best, ends, means))
    # Check membership in the full tree set and each pure Hider deviation.
    distribution = two_ball_policy(c, boxes)
    assert distribution.keys() <= set(trees(boxes,2))
    target = {i: price for group, price in blocks(c,boxes) for i in group}
    for x in X:
        expected = sum(p*dot(c,play(tree,x,len(c))[0]) for tree,p in distribution.items())
        assert expected == target[x[0]] <= max(means)
    return means


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Re-enable Python assertions.')
    audit_trees(3,3)
    X, profiles = audit_trees(4,2)
    samples = [x[::-1] for x in multisets(range(1,6),4)]
    samples += [(10,9,1,1), (10000,1000,100,99), (13,9,3,1),
                (10000001,8000000,6000000,2000000),
                (9999999,8000000,6000000,2000000), (50,50,2,1)]
    for c in samples:
        means = audit_costs(c, X, profiles)
        if c in ((5,4,3,1), (4,3,2,1)) or c[0] > 5:
            print(c, 'prefix means', *means)
    print('All pure-strategy inequalities passed for',len(samples),'four-box cost vectors.')
