"""Independent classification and comparison of contact patterns, including literal witnesses."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import gzip, json

CC = tuple(combinations(range(5), 2))
TR = tuple(combinations(range(5), 3))
BLOCKS = CC + TR
bits = lambda b: sum(1 << CC.index(e) for e in combinations(b, 2))
EDGE = tuple(map(bits, BLOCKS))
actions = [
    [1 << BLOCKS.index(tuple(sorted(p[x] for x in b))) for b in BLOCKS]
    for p in permutations(range(5))
]


@cache
def orbit(f):
    active = [i for i in range(20) if f >> i & 1]
    return frozenset(sum(p[i] for i in active) for p in actions)


def family(contacts):
    r = 0
    for b in contacts:
        k = 1 << BLOCKS.index(tuple(sorted(b)))
        assert not r & k
        r |= k
    return r


def families():
    result = {}

    def visit(i, r, used):
        if i == len(BLOCKS):
            z = min(orbit(r))
            result[z] = result.get(z, 0) + 1
            return
        visit(i + 1, r, used)
        if not used & EDGE[i]:
            visit(i + 1, r | 1 << i, used | EDGE[i])

    visit(0, 0, 0)
    assert all(n == len(orbit(f)) for f, n in result.items())
    return result


def old_literal(f):
    # Buy both spokes of each packed page. Construct the entire auxiliary graph
    # to verify each possible extension of two disjoint clique triangles.
    blocks = [b for i, b in enumerate(BLOCKS) if f >> i & 1]
    E = list(CC)
    pages = []
    for k, b in enumerate(blocks):
        z = 5 + k
        E.extend((u, z) for u in b)
        for u, v in combinations(b, 2):
            pages.append(
                (E.index((u, v)), (1 << E.index((u, z))) | (1 << E.index((v, z))))
            )
    core = [sum(1 << CC.index(e) for e in combinations(t, 2)) for t in TR]
    triangles = core + [1 << i | s for i, s in pages]
    covers = [
        sum(1 << CC.index(e) for e in CC if (e[0] in t) == (e[1] in t)) for t in TR
    ]
    for i, P in enumerate(core):
        for q in core[:i]:
            if P & q:
                continue
            used = P | q
            poss = [(i, sp) for i, sp in pages if not (used >> i & 1)]

            def get(k, pack, bought):
                for X in covers:
                    allbuy = X | bought
                    if all(t & allbuy or not t & pack for t in triangles):
                        return True
                for j in range(k, len(poss)):
                    u, s = poss[j]
                    t = (1 << u) | s
                    if not t & pack and get(j + 1, pack | t, bought | s):
                        return True
                return False

            if get(0, used, 0):
                return True
    return False


def classify(cases, old_file=None):
    patterns = families()
    passing = {f: old_literal(f) for f in patterns}
    wanted = {min(orbit(family(c["contacts"]))) for c in cases}
    assert len(cases) == len(wanted) == 5
    assert {f for f, done in passing.items() if not done} == wanted
    if old_file:
        catalog = {}
        with gzip.open(old_file, "rt") as fp:
            for ln in fp:
                tri, counts, weight, witness = json.loads(ln)
                bs = [p for p, n in zip(CC, counts) for _ in range(n)] + [
                    p for i, p in enumerate(TR) if tri >> i & 1
                ]
                if any(
                    n > 1
                    for n in Counter(e for b in bs for e in combinations(b, 2)).values()
                ):
                    continue
                code = min(orbit(family(bs)))
                assert code not in catalog
                catalog[code] = (weight, witness is not None)
        assert catalog == {f: (n, passing[f]) for f, n in patterns.items()}
    print(
        "Labeled families",
        sum(patterns.values()),
        "orbits",
        len(patterns),
        "direct old-method witnesses",
        sum(passing.values()),
        "residual orbits",
        len(wanted),
    )
    print(
        "Orbit counts by number of triple blocks",
        dict(
            sorted(
                Counter(
                    sum(1 for i in range(10, 20) if f >> i & 1) for f in patterns
                ).items()
            )
        ),
    )
