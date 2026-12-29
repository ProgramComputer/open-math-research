"""Independent checks for the blind review. Run with python3 reader.py."""

from fractions import Fraction as F
from itertools import permutations, product


def check_charges(n):
    """Recover columns by testing individual comparator terms in the cost bounds."""
    maximum = 0
    triples = 0
    for a in range(n):
        for b in range(n - a):
            c = n - a - b
            triples += 1
            dual = set(range(a + b, n))
            approve = [set(range(a)) | dual, set(range(a, a + b)) | dual]
            serial = [4 * k * (k + 2 * c) for k in (a, b)]
            pair = 3 * c * (n + 4 * c + 4)
            for label in (0, 1):
                for agent in approve[label]:
                    # A formal unit charge, which need not itself be a metric.
                    def cost(i, f):
                        return int(i == agent and f == label)

                    excess = 0
                    for f in (0, 1):
                        g = 1 - f
                        for i, j in product(approve[f] - dual, approve[g]):
                            probability = F(serial[f], len(approve[f] - dual) * len(approve[g]))
                            x, y = cost(i, f), cost(j, g)
                            loss = sum(2 * x for k in approve[f] if k != i)
                            loss += sum(2 * x + (2 * y if k != j else 0) for k in approve[g])
                            excess += probability * loss
                    for i in dual:
                        combined = cost(i, 0) + cost(i, 1)
                        for f in (0, 1):
                            for k in approve[f] - {i}:
                                excess += F(pair, c) * (cost(i, f) + F(combined, 2))
                    maximum = max(maximum, excess / (2 * (sum(serial) + pair)))
    return triples, maximum


def check_slacks():
    # After cancellation of the common rational term these polynomials
    # have degree at most two per variable. A 3 x 3 x 3 grid suffices.
    for a, b, c in product(range(1, 4), repeat=3):
        n, d = a + b + c, a - b
        u, v, w = 4*a*(a+2*c), 4*b*(b+2*c), 3*c*(n+4*c+4)
        total = u + v + w
        assert total == 2*n*n + 7*c*n + 6*c*c + 2*d*d + 12*c
        # 4 times slack, with 4V/(a+c) removed from both sides.
        sx = 6*total - 16*(a+2*c)*(n+c-1) - 4*v
        sz = 6*total - 4*v - 3*(n+4*c+4)*(4*c-4+3*a+b)
        assert sx == 8*d*d + 2*c*n + 24*c*c + 104*c + 16*a
        assert sz == (15*a*a + 5*b*b - 12*a*b + 9*a*c + 7*b*c + 30*c*c
                      - 24*a + 84*c + 48)


def check_metric(k):
    """Use epsilon = 1/k. All lengths are in units of 1/(4k)."""
    unit = 4 * k
    sites = range(4)
    center = 4
    orders = list(permutations(sites))
    points = range(5 + len(orders))
    dist = [[0 if i == j else 100 * unit for j in points] for i in points]
    for i in sites:
        dist[i][center] = dist[center][i] = unit + 4*i
    for i, order in enumerate(orders, 5):
        for r, site in enumerate(order):
            dist[i][site] = dist[site][i] = 4*unit + k*r
    for t, i, j in product(points, repeat=3):
        dist[i][j] = min(dist[i][j], dist[i][t] + dist[t][j])
    for i, j, t in product(points, repeat=3):
        assert dist[i][j] <= dist[i][t] + dist[t][j]
        assert (dist[i][j] == 0) == (i == j)
        assert dist[i][j] == dist[j][i]
    for i, order in enumerate(orders, 5):
        assert [dist[i][s] for s in order] == [4*unit + k*r for r in sites]
    for i in points:
        assert len({dist[i][s] for s in sites}) == 4
    for start in (0, 1):
        ranking = lambda i: sorted(range(start, 4), key=lambda s: dist[i][s])
        assert ranking(0)[0] == ranking(center)[0] == start
        assert ranking(2)[:2] == [2, start]
    feasible = list(permutations(sites, 2))
    for n in range(2, 13):
        for a in range(1, n):
            b = n - a
            groups = [0]*a + [1]*b

            def social(positions, outcome):
                return sum(dist[p][outcome[g]] for p, g in zip(positions, groups))

            for r in (0, 1):
                for s in (1, 2, 3):
                    zero = tuple(s if g == r else 0 for g in (0, 1))
                    positions = [zero[g] for g in groups]
                    assert [o for o in feasible if social(positions, o) == 0] == [zero]
            for privileged in (0, 1):
                total = 0
                for i, g in enumerate(groups):
                    positions = [2 if other == g else 0 for other in groups]
                    positions[i] = center
                    costs = {o: social(positions, o) for o in feasible}
                    assert unit <= min(costs.values()) <= unit + 8
                    forced = int(g != privileged)
                    if i == groups.index(g):
                        # All choices of the special voter within this group
                        # give the same costs because their positions permute.
                        worst = min(v for o, v in costs.items() if o[g] == forced)
                        count = n if g == privileged else groups.count(g)
                        assert worst >= unit * (2*count - 1)
                    else:
                        worst = min(costs.values())
                    total += groups.count(g) * worst
                assert total >= unit * (3*(a*a + b*b) + 2*(a*b - n))


def check_two():
    """Test the special mixed rule on line metrics with equal-distance ties."""
    cases = 0
    points = range(5)
    for sites in ((0, 4), (0, 2, 4), (0, 1, 3, 4)):
        def rule(x, y):
            # Double approval at x, single approval of the first label at y.
            pair = sorted(sites, key=lambda s: (abs(s-x), s))[:2]
            return sorted(pair, key=lambda s: (abs(s-y), s))

        def costs(x, y, out):
            return sum(abs(s-x) for s in out), abs(out[0]-y)

        for x, y in product(points, repeat=2):
            actual = costs(x, y, rule(x, y))
            opt = min(sum(costs(x, y, o)) for o in permutations(sites, 2))
            assert sum(actual) <= 2*opt
            for z in points:
                assert actual[0] <= costs(x, y, rule(z, y))[0]
                assert actual[1] <= costs(x, y, rule(x, z))[1]
            cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Assertions must be enabled.")
    for n, expected in [(3, (6, F(99, 130))), (4, (10, F(9, 10))), (5, (15, F(304, 309)))]:
        result = check_charges(n)
        assert result == expected
        print(n, *result)
    check_slacks()
    print("Slack identities passed.")
    for k in (5, 16, 997):
        check_metric(k)
        print("Star, ranking reports and lower tests passed for epsilon =", F(1, k))
    print("Mixed two-agent profiles checked", check_two())
