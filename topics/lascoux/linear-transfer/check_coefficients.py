"""Independent small integer checks of the transfer theorem (Python 3.10+)."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
import json


@cache
def image(exps, sigma):
    # Evaluate a monomial by multiplying the actual geometric progressions.
    a = [1]
    for m, mode in zip(exps, sigma):
        if mode == 2:
            a = [0]*m + a
        if mode == 1:
            a = [sum(a[max(i-m, 0):i+1]) for i in range(len(a)+m)]
    return a + [0]*(sum(exps)+1-len(a))


def expand(labels, forms):
    # Each form is a vector of natural coefficients. Pick a summand and a copy.
    choices = [[j for j, w in enumerate(f) for _ in range(w)] for f in forms]
    return Counter(tuple(word.count(i) for i in range(labels)) for word in product(*choices))


def row(expansion, n, sigma):
    result = [0]*(n+1)
    for exps, c in expansion.items():
        for i, value in enumerate(image(exps, sigma)):
            result[i] += value*c
    return result


def compare(a, b):
    assert len(a) == len(b)
    for i, x in enumerate(a):
        for j in range(i+1, len(a)):
            if x*b[j] < a[j]*b[i]:
                raise AssertionError((a, b, i, j))


def check(labels, max_weight, max_length):
    palette = list(product(range(max_weight+1), repeat=labels))
    states = list(product(range(3), repeat=labels))
    moves = [(a,b) for a in states for b in states if a != b
             and all(x <= y for x,y in zip(a,b))]
    old = {}
    counts = []
    for n in range(max_length+1):
        now = {}
        deletions = 0
        for f in combinations_with_replacement(palette, n):
            e = expand(labels, f)
            rows = {s: row(e, n, s) for s in states}
            now[f] = rows
            for a in rows.values():
                compare(a+[0], [0]+a)
                nz = [i for i,x in enumerate(a) if x]
                assert not nz or len(nz) == nz[-1]+1-nz[0]
            for s, t in moves:
                compare(rows[s], rows[t])
            for g in {f[:i]+f[i+1:] for i in range(n)}:
                for s, b in rows.items():
                    a = old[g][s]
                    compare(a+[0], b)
                    compare(b, [0]+a)
                    deletions += 1
        counts.append(dict(factors=n, products=len(now), rows=len(now)*len(states),
                           state_comparisons=len(now)*len(moves),
                           deletion_sandwiches=deletions))
        old = now
    return dict(labels=labels, max_weight=max_weight, counts=counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    print(json.dumps([check(3, 1, 5), check(3, 2, 3), check(4, 1, 3)], indent=2))
