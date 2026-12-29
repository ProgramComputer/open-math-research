"""Three-period inventory certificate. Run with python3 verify.py (Python 3.9+).

Two checks use integer arithmetic. The dynamic program charges each demand
branch at the time it occurs. The policy enumeration sums path costs only at
the leaves. No noninteger order is searched here. See the rounding lemma.
"""
from functools import lru_cache
from itertools import product

DEMAND = ((2, 24), (9, 1))
ACTIONS = range(4)
ROOT = {
    1: (926650, 718525, 663275, 641025),
    2: (624775, 647650, 625400, 633150),
    3: (553900, 609775, 617525, 553275),
}


@lru_cache(None)
def row(n, x):
    """Optimum conditional on each first order, scaled by 25**n."""
    scores = []
    for q in ACTIONS:
        cost = (5*(q > 0) + q)*25**n
        for d, mass in DEMAND:
            end = x+q-d
            stage = max(2*end, -17*end)
            future = min(row(n-1, end)) if n > 1 else 0
            cost += mass*(stage*25**(n-1) + future)
        scores.append(cost)
    return tuple(scores)


def enumerate_policies(x):
    """Evaluate every possible order at every history, using breadth-first indices."""
    best = [None]*4
    count = 0
    for policy in product(range(4), repeat=7):
        score = 0
        for bits in product((0, 1), repeat=3):
            stock, node, cost, weight = x, 0, 0, 1
            for high in bits:
                q = policy[node]
                if q:
                    cost += 5 + q
                stock += q - (9 if high else 2)
                cost += 2*stock if stock >= 0 else 17*(-stock)
                if not high:
                    weight *= 24
                node = 2*node + 1 + high
            score += weight*cost
        first = policy[0]
        if best[first] is None or score < best[first]:
            best[first] = score
        count += 1
    assert count == 4**7
    return tuple(best)


def check():
    for x in range(-17, 8):
        optimum = -106-425*x if x <= -1 else (294-25*x if x <= 1 else 31*x+57)
        assert min(row(1, x)) == optimum
    print("Two periods, units of 1/625")
    for x in (*range(-8, -2), *range(-1, 5)):
        print(x, *row(2, x))
    print("Three periods, units of 1/15625")
    for x, target in ROOT.items():
        costs = row(3, x)
        assert costs == target == enumerate_policies(x)
        assert costs.count(min(costs)) == 1
        assert costs.index(min(costs)) == (0 if x == 2 else 3)
        print(x, *costs)
    assert min(ROOT[2][1:]) - ROOT[2][0] == ROOT[3][0] - ROOT[3][3] == 625
    print("Dynamic program and all 16384 integer policies per start agree.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O.")
    check()
