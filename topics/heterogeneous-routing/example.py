"""Check every grid split by solving individual marginal equations at a fixed load."""
from fractions import Fraction as F
from itertools import product
from collections import Counter

# f(x) = a + b*x + c*x*x, including the entry charge of a dormant link.
curves = [(1, 1, 0), (2, 0, F(1, 5)), (6, 1, 0)]
y = tuple(map(F, (3, 3, 0)))
price = [a + b*t + c*t*t for (a, b, c), t in zip(curves, y)]
slope = [b + 2*c*t for (_, b, c), t in zip(curves, y)]
total = sum(y)
users = 3
indices = range(3)


def check(condition):
    if not condition:
        raise ArithmeticError("exact comparison failed")


def row(demand):
    # Test each possible set of positive flows, independently of the interval rule.
    if demand == 0:
        return (F(0),) * 3
    rows = []
    for mask in range(1, 8):
        active = [i for i in indices if mask & (1 << i)]
        level = ((demand + sum(price[i]/slope[i] for i in active)) /
                 sum(1/slope[i] for i in active))
        z = tuple((level-price[i])/slope[i] if i in active else F(0) for i in indices)
        if all(z[i] > 0 if i in active else price[i] >= level for i in indices):
            check(sum(z) == demand)
            rows.append(z)
    check(len(rows) == 1)
    return rows[0]


def equilibrium_at_y(demands):
    X = tuple(row(d) for d in demands)
    return tuple(map(sum, zip(*X))) == y


if __name__ == "__main__":
    check(sum(price[i]*y[i] for i in indices) == F(117, 5))
    check(tuple(price[i]+slope[i]*y[i]/users for i in indices) == (5, 5, 6))
    counts = Counter()
    for i, j in product(range(37), repeat=2):
        if i+j > 36:
            continue
        d = (F(i, 6), F(j, 6), F(36-i-j, 6))
        actual = equilibrium_at_y(d)
        predicted = all(F(1, 6) <= w <= F(23, 6) for w in d)
        check(actual == predicted)
        counts[actual] += 1
    check(counts == {True: 397, False: 306})
    print("397 of 703 splits admit the maximizing loads, 306 do not.")
    for d in (F(1, 6), F(2), F(23, 6)):
        print(str(d), tuple(map(str, row(d))))
