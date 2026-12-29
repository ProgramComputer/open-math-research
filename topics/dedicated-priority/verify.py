"""Exact local checks for the three-server priority example.

Run with Python 3.10+ and no dependencies. The manuscript proves the
bounds off the binary cube and passes to the infinite horizon.
"""
from fractions import Fraction as F
from itertools import product

cost = (1, 1, 3)
rates = ((4, 0, 1), (0, 6, 1), (0, 0, F(1, 10)))
delta = F(1, 10000)
discount = 1
q = 3 * delta + sum(max(row) for row in rates)
D = discount + q
classes = "ABC"
start = (1, 1, 1)

# Strings give the classes assigned to servers 1, 2, and 3 in order.
witness = {
    (0, 0, 0): "---", (1, 0, 0): "A--", (0, 1, 0): "-B-", (1, 1, 0): "AB-",
    (0, 0, 1): "C--", (1, 0, 1): "AC-", (0, 1, 1): "CB-", (1, 1, 1): "CB-",
}


def actions(x):
    for a in map("".join, product(classes + "-", repeat=len(rates))):
        if any(a.count(k) > n for k, n in zip(classes, x)):
            continue
        if all(k == "-" or row[classes.index(k)] > 0 for row, k in zip(rates, a)):
            yield a


def hold(x):
    return sum(c * n for c, n in zip(cost, x))


def moves(x, a, arrival):
    for j in range(3):
        yield arrival, tuple(n + (i == j) for i, n in enumerate(x))
    for row, k in zip(rates, a):
        if k != "-":
            j = classes.index(k)
            yield row[j], tuple(n - (i == j) for i, n in enumerate(x))


def operator(x, a, f):
    stay = q
    num = F(hold(x))
    for r, y in moves(x, a, delta):
        assert min(y) >= 0
        stay -= r
        num += r * f(y)
    assert stay >= 0
    return (num + stay * f(x)) / D


def value(x):
    assert x in witness
    return F(x[0], 5) + F(x[1], 7) + F(3 * x[2], 2) + F(x == start, 10)


def lower(x):
    return value(x) - F(1, 1000) if x in witness else F(0)


def upper(x):
    return (value(x) if x in witness else hold(x)) + F(1, 200)


def main():
    assert set(witness) == set(product(range(2), repeat=3))
    assert all(row[0] == 0 for row in rates[1:])
    assert all(cost[0] * rates[0][0] > cost[j] * rates[0][j] for j in (1, 2))
    assert all(0 < delta < rates[i][i] for i in range(3))
    assert D == F(111003, 10000)
    assert 8 * 3 * delta < F(1, 200)
    assert 6 * delta < F(1, 1000)
    assert 5 * delta < F(1, 200)
    checked, priority = {}, {}
    n_checks = 0
    for x in sorted(witness, key=sum):
        costs = {}
        for a in actions(x):
            branches = [(r, y) for r, y in moves(x, a, 0) if r]
            num = hold(x) + sum(r * checked[y] for r, y in branches)
            den = discount + sum(r for r, y in branches)
            costs[a] = F(num) / den
            assert lower(x) <= operator(x, a, lower)
            if x == start and a[0] == "A":
                priority[a] = operator(x, a, lower)
            n_checks += 1
        best = min(costs.values())
        assert best == costs[witness[x]] == value(x)
        assert operator(x, witness[x], upper) <= upper(x)
        assert 0 <= best <= min(2, hold(x))
        checked[x] = best
        print("".join(map(str, x)), len(costs), witness[x], best)
    assert costs["ABC"] - costs["CB-"] == F(4, 185)
    assert costs["AC-"] - costs["CB-"] == F(3, 70)
    assert len(priority) == 5
    assert min(priority.values()) == priority["ABC"] == F(1525693, 777021)
    gap = min(priority.values()) - upper(start)
    assert gap == F(2433419, 155404200) > F(3, 200)
    print("Binary state-action pairs checked", n_checks)
    for a, bound in priority.items():
        print("First priority action", a, "lower bound", bound)
    print("Witness upper bound", upper(start))
    print("Certified gap at least", gap)


if __name__ == "__main__":
    main()
