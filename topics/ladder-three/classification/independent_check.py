"""Independent ladder enumerator by packing whole pieces at the first vertex."""
from collections import Counter
from fractions import Fraction
from functools import cache
import json
from pathlib import Path


def rooted_pieces(cap, parity):
    # A connected piece with at most cap edges extends at most cap columns.
    edges = tuple(
        (u, v)
        for u in range(parity, 2 * (cap + 1))
        for v in (u + 1, u + 2)
        if v < 2 * (cap + 1) and (v == u + 2 or u % 2 == 0)
    )
    found = Counter()
    seen = {0}
    stack = [(0, 1 << parity)]
    while stack:
        chosen, vertices = stack.pop()
        if chosen:
            found[vertices >> parity] += 1
        if chosen.bit_count() == cap:
            continue
        for i, (u, v) in enumerate(edges):
            endpoints = (1 << u) | (1 << v)
            candidate = chosen | (1 << i)
            if endpoints & vertices and candidate not in seen:
                seen.add(candidate)
                stack.append((candidate, vertices | endpoints))
    return tuple(found.items())


def packing_polynomial(n, cap):
    shapes = [rooted_pieces(cap, parity) for parity in (0, 1)]

    @cache
    def suffix(i, used):
        if i == 2 * n:
            return (1,)
        if used & 1:
            return suffix(i + 1, used >> 1)
        remaining = 2 * n - i
        result = list(suffix(i + 1, used >> 1))
        for vertices, multiplicity in shapes[i % 2]:
            if vertices.bit_length() > remaining or vertices & used:
                continue
            for j, count in enumerate(suffix(i + 1, (used | vertices) >> 1), 1):
                if j == len(result):
                    result.append(0)
                result[j] += multiplicity * count
        return tuple(result)

    return list(suffix(0, 0))


def ladder_edges(n):
    return [(2 * j, 2 * j + 1) for j in range(n)] + [
        (i, i + 2) for i in range(2 * n - 2)
    ]


def all_edge_subsets(n, caps):
    """Invert a full edge-subset histogram of maximum component size."""
    edges = ladder_edges(n)
    counts = [[0] * (n + 1) for _ in range(len(edges) + 1)]
    for mask in range(1 << len(edges)):
        parent = list(range(2 * n))
        count = [0] * (2 * n)
        while mask:
            bit = mask & -mask
            mask -= bit
            u, v = edges[bit.bit_length() - 1]
            while parent[u] != u:
                u = parent[u]
            while parent[v] != v:
                v = parent[v]
            if u != v:
                parent[v] = u
                count[u] += count[v]
                count[v] = 0
            count[u] += 1
        counts[max(count)][sum(c > 0 for c in count)] += 1
    return {cap: [sum(row[k] for row in counts[:cap + 1]) for k in range(n + 1)]
            for cap in caps}


def value(poly, point, order=0):
    for _ in range(order):
        poly = [i * coef for i, coef in enumerate(poly) if i]
    return sum(coef * point ** i for i, coef in enumerate(poly))


def laguerre(poly, point):
    return value(poly, point, 1) ** 2 - value(poly, point) * value(poly, point, 2)


def main():
    data = json.loads(Path(__file__).with_name("witnesses.json").read_text())
    witness = data["laguerre"][0]
    n = witness["length"]
    p = packing_polynomial(n, 6)
    x = Fraction(-33, 5)
    assert p == witness["coefficients"]
    assert 5 ** (2 * n - 2) * laguerre(p, x) == witness["numerator"] < 0
    print("Cap-six, length-89 coefficients and negative Laguerre numerator reproduced.")

    p, q = (packing_polynomial(n, 6) for n in (84, 85))
    assert p == data["wronskian"]["p"] and q == data["wronskian"]["q"]

    def wronskian(x):
        return value(q, x, 1) * value(p, x) - value(p, x, 1) * value(q, x)

    assert 100 ** 168 * wronskian(Fraction(-659, 100)) == data["wronskian"]["numerator"] < 0
    assert wronskian(0) == 322
    print("Cap-six, length-84/85 coefficients and Wronskian reproduced.")

    rows = all_edge_subsets(8, (7, 8))
    assert rows[8] == data["diagonal"]
    assert laguerre(rows[7], -4) == -150397662249
    assert laguerre(rows[8], -4) == -434928510089
    print("Diagonal and cap-seven examples reproduced by literal edge-subset enumeration.")


if __name__ == "__main__":
    main()
