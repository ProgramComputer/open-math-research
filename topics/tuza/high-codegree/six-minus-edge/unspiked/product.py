"""Check the entire product of rooted links using two explicitly specified templates."""

import sys
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path


def pairs(t):
    return set(combinations(sorted(t), 2))


def recipes():
    tips = (4, 5)
    cover = {(0, 1), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3)}
    packs = [
        [(0, 1, 5), (0, 2, 4), (1, 2, 3)],
        [(0, 2, 4), (0, 3, 5), (1, 2, 5), (1, 3, 4)],
    ]
    core = pairs(range(6)) - {tips}
    tri = [pairs(t) for t in combinations(range(6), 3) if pairs(t) <= core]
    assert all(t & cover for t in tri)
    rows = set()
    for pack in packs:
        used = set().union(*(pairs(t) for t in pack))
        assert len(used) == 3 * len(pack) and used <= core
        for centers in permutations(range(4)):
            for order in permutations(tips):
                perm = centers + order

                def move(edges, perm):
                    return {tuple(sorted((perm[i], perm[j]))) for i, j in edges}

                need = move(used, perm)
                paid = move(cover, perm)
                keys = []
                for c in range(4):
                    b = sum(1 << j for j in range(2) if (c, 4 + j) in need)
                    f = sum(1 << j for j in range(2) if (c, 4 + j) in paid)
                    keys.append(4 * b + f)
                rows.add((len(cover) - 2 * len(pack), *keys))
    return sorted(rows)


def dominates(a, b):
    return all(x >= y for x, y in zip(a, b))


def start(path):
    rules = recipes()
    columns = sorted({k for d, *keys in rules for k in keys})
    rules = [(d, *(columns.index(k) for k in keys)) for d, *keys in rules]
    known = defaultdict(list)
    for line in path.read_text().splitlines():
        a, b, z, m, mult, *p = map(int, line.split())
        assert mult > 0 and len(p) == 16
        known[(*(p[k] for k in columns), -a - z, -b - z)].append((a, b, z, m))

    def reduced(arr):
        return any(d + sum(p[k] for p, k in zip(arr, keys)) <= 0 for d, *keys in rules)

    maxima = []
    for v in sorted(known, key=lambda r: (sum(r), r), reverse=True):
        if not any(dominates(p, v) for p in maxima):
            maxima.append(v)
    print("required boundary keys", columns, "maximal vectors", maxima)
    grouped = defaultdict(list)
    for v in known:
        i = next(j for j, p in enumerate(maxima) if dominates(p, v))
        grouped[i].append(v)
    stats = Counter()
    residual = set()
    for ix in combinations_with_replacement(range(len(maxima)), 4):
        m = [maxima[i] for i in ix]
        if any(sum(-v[t] for v in m) > 7 for t in (-1, -2)):
            stats["capacity"] += 1
            continue
        if reduced(m):
            stats["ordinary envelope"] += 1
            continue
        stats["saturated envelope"] += 1
        assert all(sum(-v[t] for v in m) == 7 for t in (-1, -2))
        eligible = [[v for v in grouped[i] if v[-2:] == maxima[i][-2:]] for i in ix]
        print(
            "saturated envelope",
            [v[-2:] for v in m],
            "eligible price profiles",
            list(map(len, eligible)),
        )
        for ps in product(*eligible):
            if reduced(ps):
                stats["ordinary refined"] += 1
            else:
                stats["residual profiles"] += 1
                residual.update(
                    tuple(sorted(candidate))
                    for candidate in product(*(known[p] for p in ps))
                )
    print(
        "root price profiles",
        len(known),
        "maximal",
        len(maxima),
        "two-template orientations",
        len(rules),
    )
    print("maximal-product and refinement counts", dict(stats))
    print("remaining canonical tuples", sorted(residual))
    assert sorted(residual) == [
        ((1, 1, 0, 7166), (2, 2, 0, 15390), (2, 2, 0, 15390), (2, 2, 0, 15390)),
        ((1, 1, 0, 23550), (2, 2, 0, 15390), (2, 2, 0, 15390), (2, 2, 0, 15390)),
    ]


if __name__ == "__main__":
    start(Path(sys.argv[1]))
