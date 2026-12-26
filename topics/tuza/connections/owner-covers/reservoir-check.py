"""Finite auxiliary checks for reservoir.md and near-maximum.md. Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations, product


def subsets(items):
    items = sorted(items)
    for r in range(len(items) + 1):
        yield from (frozenset(q) for q in combinations(items, r))


def edge(i, j):
    return min(i, j), max(i, j)


def edges(vertices):
    return set(combinations(sorted(vertices), 2))


V, X = set(range(4)), set(range(4, 7))
RED = {(0, 2), (1, 3)}
BLUE = edges(V) - RED


def blocks():
    covers = [C for C in subsets(edges(V))
              if all(C & edges(T) for T in combinations(V, 3))]
    total = 0
    for left in subsets(V):
        required = {e for e in BLUE if (e[0] in left) == (e[1] in left)}
        cost = min(len(C) for C in covers if required <= C)
        assert cost == 2 + abs(2-len(left))
        total += cost
    assert F(total, 16) == F(11, 4)
    for z in (F(k, 20) for k in range(21)):
        s = z * (1-z)
        average = 2 + 4*s*(z*z + (1-z)**2) + 2*(z**4 + (1-z)**4)
        assert average == 4-4*s-4*s*s >= F(11, 4)
    print("block cuts", 16, "mean", F(total, 16))


def link_tests():
    options = [A for A in subsets(V) if not (edges(A) & RED)]
    assert len(options) == 9
    families = kept = partitions = 0
    for values in product(options, repeat=len(X)):
        N = dict(zip(sorted(X), values))
        families += 1
        full = {(v, x) for x in X for v in N[x]}
        cap = max(len(N[x] & N[y]) for x, y in edges(X))
        active = {(v, w, x) for (v, w) in BLUE for x in X if {v, w} <= N[x]}
        assert len(active) == len({x for v, w, x in active})
        G = edges(V) | edges(X) | full
        contacts = {T for T in combinations(sorted(V | X), 3)
                    if edges(T) <= G and edges(T) & RED}
        assert contacts == set(combinations(sorted(V), 3))
        for J in subsets(edges(X)):
            if len(J) == 3:
                continue
            deg = {x: sum(x in e for e in J) for x in X}
            d0 = F(len(X)**2, 4)-len(J)
            for links in subsets(full):
                if any((v, x) in links and (v, y) in links
                       for v in V for (x, y) in J):
                    continue
                kept += 1
                can_keep = {e for e in BLUE if not any(
                    (e[0], x) in links and (e[1], x) in links for x in X)}
                for z in X:
                    if deg[z] != max(deg.values()):
                        continue
                    partitions += 1
                    Y = {x for x in X if edge(x, z) in J}
                    assert not J & edges(Y)
                    M = sum(edge(x, y) not in J for x in Y for y in X-Y)
                    assert (len(Y) - F(len(X), 2))**2 <= d0
                    assert M <= 2*d0
                    assigned = {}
                    total = 0
                    for v in V:
                        a = sum((v, x) in links for x in Y)
                        b = sum((v, x) in links for x in X-Y)
                        assigned[v] = (a >= b)
                        total += a*b
                    assert total <= cap*M
                    spent = sum(assigned[v] == (x in Y) for v, x in full-links)
                    forced = sum((v, w) in can_keep and
                                 assigned[v] == assigned[w] == (x in Y)
                                 for v, w, x in active)
                    assert forced <= spent
    print("link families", families, "kept configurations", kept,
          "maximum-degree partitions", partitions)


def exponents():
    d, n, t = 4, 11, 10
    P, L = n + d, n+t-d
    a, b = F(29, 2), F(33, 2)
    assert 3*d < 14 < P and P-2 > n
    assert 2*a-L > max(n, t) and 2*b-L > max(P, t)
    assert a < P and b < L
    assert L < 2*t and n-2*d > 0 and t-2*d > 0
    assert n-2*d-(t-d) == -3
    assert 2*(n-d) < P and b-(t-2*d) < P
    assert t-d > d and n-d < t
    print("powers of h", "blocks", P, "links", L, "collision allowance", 2*(n-d))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    blocks()
    link_tests()
    exponents()
