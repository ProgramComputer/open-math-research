"""Exact check from the original deterministic switching-cost model, Python 3.9+."""
from functools import lru_cache

# Coordinates A, C, B. The server starts outside all three queues.
A, C, B, OUT = range(4)
names = "ACB"
fees = (1, 1, 3)
rates = (2, 10, 2)


def successors(x, last):
    holding = sum(n * c for n, c in zip(x, rates))
    for i, count in enumerate(x):
        if count == 0:
            continue
        y = list(x)
        y[i] -= 1
        if i != B:
            y[B] += 1
        cost = holding + (0 if i == last else fees[i])
        yield i, tuple(y), cost


@lru_cache(None)
def optimum(x, last):
    if sum(x) == 0:
        return 0, 1, ""
    candidates = []
    for i, y, cost in successors(x, last):
        value, ways, suffix = optimum(y, i)
        candidates.append((cost + value, ways, names[i] + suffix))
    low = min(v for v, _, _ in candidates)
    count = sum(num for v, num, _ in candidates if v == low)
    return low, count, next(w for v, _, w in candidates if v == low)


def words(x, last):
    if sum(x) == 0:
        yield 0, ""
    for i, y, cost in successors(x, last):
        for rest_cost, rest in words(y, i):
            yield cost + rest_cost, names[i] + rest


def predicted(m):
    n = m + 1
    tail = "AABB" * ((n - 1) // 2)
    return "C" + ("B" if n % 2 else "ABB") + tail


def check():
    for m in range(1, 101):
        start = (m, 1, 0)
        score, count, word = optimum(start, OUT)
        assert (score, count, word) == (2*m*m + 9*m + 16, 1, predicted(m))
        by_action = {names[i]: c + optimum(y, i)[0]
                     for i, y, c in successors((m, 0, 1), C)}
        assert set(by_action) == {"A", "B"}
        assert by_action["A"] - by_action["B"] == (-1 if m % 2 else 1)
        if m <= 2:
            paths = sorted(words(start, OUT))
            print("m =", m, "all feasible lists", paths)
            assert paths[0] == (score, word) and paths[1][0] > score
            print("Conditional suffix minima", by_action)
    print("Exact costs, unique lists and strict action gaps checked for m = 1,...,100")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use python3 verify.py without -O")
    check()
