"""Exact tests of the two-ball strategies. Python 3.9+, standard library."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import factorial


def final_order(items, scores):
    """Yield (order, probability) using the finite threshold law."""
    cuts = sorted(set(scores.values()) | {0, 1})
    for low, high in zip(cuts, cuts[1:]):
        front = tuple(i for i in items if scores[i] >= high)
        back = tuple(i for i in items if scores[i] < high)
        probability = Q(high-low, factorial(len(front))*factorial(len(back)))
        for p in permutations(front):
            for q in permutations(back):
                yield p+q, probability


def plans(c):
    """Construct each suffix plan. Indices start at zero in this script."""
    n = len(c)
    D = [sum(c[i:]) for i in range(n)]
    W = [c[i]*D[i] for i in range(n)]
    G = [sum(c[:i+1])+Q(D[i]**2+sum(x*x for x in c[i:]), 2*D[i])
         for i in range(n)]
    blocks = []
    steps = {}
    for i in reversed(range(n)):
        a, total = c[i], D[i]
        tail = total-a
        # Levels include the constant sum(c[:i]) to avoid relabelling.
        end, mass, mean = i+1, W[i], G[i]
        count = 0
        for stop, weight, level in blocks:
            if level <= mean:
                break
            mean = Q(mean*mass+weight*level, mass+weight)
            end, mass = stop, mass+weight
            count += 1
        t = {i: Q(0)}
        start = i+1
        for stop, weight, level in blocks:
            for j in range(start, stop):
                t[j] = max(Q(0), (level-mean)/a)
            start = stop
        bound = Q(tail, total+max(a, tail))
        assert max(t.values()) <= bound
        f = {j: (1+t[j])*c[j]-a*t[j]
             +sum(c[h]*max(t[h], t[j]) for h in range(i+1, n))
             for j in range(i, n)}
        scores = {j: (f[j]-min(f.values()))/(total*(1-max(t.values())))
                  for j in f}
        assert all(0 <= s <= 1 for s in scores.values())
        # A delay of r means the first r boxes of the suffix plan precede i.
        tails = [Q(1)]+[t[j] for j in range(i+1, n)]+[Q(0)]
        delay = {r: x-y for r, (x, y) in enumerate(zip(tails, tails[1:])) if x != y}
        assert all(p > 0 for p in delay.values()) and sum(delay.values()) == 1
        steps[i] = delay, scores
        blocks = [(end, mass, mean)]+blocks[count:]
    levels = []
    for stop, weight, level in blocks:
        levels += [level]*(stop-len(levels))
    means = [Q(sum(w*g for w, g in zip(W[:r], G)), sum(W[:r]))
             for r in range(1, n+1)]
    assert max(means) == levels[0] == means[blocks[0][0]-1]
    return steps, levels, means


def expected_costs(c, steps):
    """Play the actual inspections against each placement.

    Only the ranking at the observed first success is sampled. The suffix
    choices on all other success branches integrate out to probability one.
    """
    n = len(c)
    pairs = list(combinations_with_replacement(range(n), 2))
    costs = defaultdict(Q)
    total_probability = Q(0)
    for delays in product(*(steps[i][0] for i in range(n))):
        order = []
        possible = {}
        probability = Q(1)
        for i in reversed(range(n)):
            r = delays[i]
            probability *= steps[i][0][r]
            assert sorted(order[:r]) == list(range(i+1, i+1+r))
            possible[i] = [i]+order[r:]
            order.insert(r, i)
        total_probability += probability
        for i in range(n):
            prefix = order[:order.index(i)]
            prefix_cost = sum(c[h] for h in prefix) + c[i]
            remaining = set(order[order.index(i):])
            # Earlier recursive insertions outside the suffix are inspected last.
            postponed = tuple(sorted((j for j in remaining if j < i), reverse=True))
            scores = steps[i][1] if not delays[i] else {j: Q(0) for j in possible[i]}
            mass = Q(0)
            for perm, p in final_order(possible[i], scores):
                mass += p
                assert set(perm+postponed) == remaining
                running = prefix_cost
                for j in perm+postponed:
                    running += c[j]
                    costs[tuple(sorted((i,j)))] += running*probability*p
            assert mass == 1
    assert total_probability == 1 and set(costs) == set(pairs)
    return costs


def best_reply(c, r):
    """Minimum cost against normalized product weights on the first r rows."""
    n = len(c)
    hidden = tuple((i,j) for i,j in combinations_with_replacement(range(n), 2)
                   if i < r)
    weights = tuple(c[i]*c[j] for i,j in hidden)

    @lru_cache(None)
    def solve(active, state):
        if not state or not state[0][1]:
            return Q(0)
        mass = sum(weights[h] for h, balls in state)
        options = []
        for i in active:
            hit, miss = [], []
            for h, balls in state:
                if i in balls:
                    k = balls.index(i)
                    hit.append((h, balls[:k]+balls[k+1:]))
                else:
                    miss.append((h, balls))
            options.append(c[i]*mass+solve(active, tuple(hit))
                           +solve(tuple(j for j in active if j != i), tuple(miss)))
        return min(options)
    original = tuple(enumerate(hidden))
    return Q(solve(tuple(range(n)), original), sum(weights))


def check(vector):
    c = tuple(map(Q, vector))
    assert all(x > 0 for x in c) and tuple(sorted(c, reverse=True)) == c
    steps, levels, means = plans(c)
    actual = expected_costs(c, steps)
    for (i, j), value in actual.items():
        assert value == levels[i], (vector, i, j, value, levels[i])
    for r, mean in enumerate(means, 1):
        assert best_reply(c, r) == mean, (vector, r)
    return means, steps[0][0]


if __name__ == '__main__':
    count = 0
    for n in range(1, 6):
        for v in combinations_with_replacement(range(1, 6), n):
            check(v[::-1])
            count += 1
    print('Passed', count, 'sorted integer cost vectors of lengths 1 through 5.')
    for v in [(10,9,1,1), (100,10,1,Q(99,100)), (4,3,2,1), (76,65,36)]:
        means, delay = check(v)
        print('Costs', tuple(map(str,v)), 'prefix means', *means,
              'first-step delay law', {r: str(p) for r,p in delay.items()})
