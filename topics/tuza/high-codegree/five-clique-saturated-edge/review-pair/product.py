"""Test the concrete base packings, then the full oriented product by exact sums."""

from itertools import combinations, permutations
from pathlib import Path
from collections import defaultdict
from functools import cache
import sys

CC = list(combinations(range(5), 2))


def E(tri):
    return frozenset(combinations(sorted(tri), 2))


def unpack(bits, seq):
    assert 0 <= bits < 1 << len(seq)
    return {t for i, t in enumerate(seq) if bits >> i & 1}


def states(row):
    mask, rule, packmask, paymask, pagepack, *ends = row
    assert len(ends) == 5
    coretri = [E(v) for v in combinations(range(5), 3)]
    pages = {i: E([u, v, 5 + i]) for i, (u, v) in enumerate(CC) if mask >> i & 1}
    others = list(pages.values())
    aux = set(CC).union(*others)
    T = [E(q) for q in combinations(range(15), 3) if E(q) <= aux]
    assert set(T) == set(coretri + others)

    def divide(r):
        if not r:
            return []
        for t in coretri:
            if t <= r and (v := divide(r - t)) is not None:
                return [t, *v]

    P = divide(unpack(packmask, CC))
    assert P is not None
    assert not (pagepack & ~mask)
    P += [pages[i] for i in pages if pagepack >> i & 1]
    used = set().union(*P)
    X = unpack(paymask, CC)
    ports = []
    for v, which in enumerate(ends):
        port = [(v, 5 + i) for i, e in enumerate(CC) if v in e and i in pages]
        ports.append(port)
        for i, e in enumerate(CC):
            if which >> i & 1:
                assert (v, 5 + i) in port
                X.add((v, 5 + i))
    assert len(used) == 3 * len(P) and P and all(X & t for t in T)

    def project(edges, port):
        return sum(1 << i for i, e in enumerate(port) if e in edges)

    return (
        len(X) - 2 * len(P),
        [16 * project(used, q) + project(X, q) for q in ports],
        list(map(len, ports)),
    )


def maxima(rows):
    # A dominating vector precedes every different vector it dominates.
    front = []
    for a in sorted(set(rows), reverse=True):
        if not any(all(x <= y for x, y in zip(a, b)) for b in front):
            front.append(a)
    return front


@cache
def turn(i, p):
    def rename(k):
        return sum((k >> j & 1) << c for j, c in enumerate(p))

    return 16 * rename(i // 16) + rename(i % 16)


def cube(mask, templates, sites):
    charges, roles, arities = zip(*(states(t) for t in templates))
    assert len(set(map(tuple, arities))) == 1
    degrees = arities[0]
    sums = [tuple(charges)]
    raw_products = 1
    counts = []
    witnesses = []
    for v, degree in enumerate(degrees):
        cols = [rule[v] for rule in roles]
        rows = set()
        perms = list(permutations(range(degree)))
        oriented = [[turn(c, p) for c in cols] for p in perms]
        for site in sites[degree]:
            for x in oriented:
                rows.add(tuple(site[i] for i in x))
        raw_products *= len(sites[degree]) * len(perms)
        f = maxima(rows)
        sums = maxima(tuple(x + y for x, y in zip(a, b)) for a in sums for b in f)
        counts.append((len(rows), len(f), len(sums)))
    worst = max(map(min, sums))
    assert worst <= 0
    print(
        "Page mask",
        mask,
        "templates",
        len(templates),
        "labeled inputs",
        raw_products,
        "distinct/maximal/partial sums",
        counts,
        "worst",
        worst,
    )


def run(literals, base):
    groups = defaultdict(list)
    for line in literals.read_text().splitlines():
        l = list(map(int, line.split()))
        groups[l[0]].append(l)
    assert set(groups) == {894, 1022, 1023}
    sites = {
        s: [
            list(map(int, line.split()))[2:]
            for line in (base / f"prices{s}.tsv").read_text().splitlines()
        ]
        for s in (3, 4)
    }
    for m in groups:
        cube(m, groups[m], sites)


if __name__ == "__main__":
    run(Path("literals.tsv"), Path("."))
