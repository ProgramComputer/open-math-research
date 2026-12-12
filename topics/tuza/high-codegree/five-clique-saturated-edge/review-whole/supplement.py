"""Graph-level replay of all five residuals, including the seven triple-contact templates."""

from itertools import combinations, permutations, product
from pathlib import Path
from collections import defaultdict
import json
from allcases import CC, TR, classify


def triangle(t):
    return frozenset(combinations(sorted(t), 2))


def wingstates(case):
    contacts = [tuple(t) for t in case["contacts"]]
    E = set(CC)
    for j, b in enumerate(contacts):
        E.update((v, j + 5) for v in b)
    T = [
        triangle(t)
        for t in combinations(range(5 + len(contacts)), 3)
        if triangle(t) <= E
    ]
    groups = [[j for j, t in enumerate(contacts) if v in t] for v in range(5)]
    factors = []
    for v, group in enumerate(groups):
        touching_triple = any(len(contacts[j]) == 3 for j in group)
        if not touching_triple:
            assert len(group) in (3, 4)
        factors.append(0 if touching_triple else len(group))
    result = []
    for p, x in case["templates"]:
        P = [triangle(t) for t in p]
        X = {tuple(sorted(e)) for e in x}
        assert len(X) == len(x) and X <= E and all(t in T for t in P)
        used = set().union(*P)
        assert P and len(used) == 3 * len(P) and all(X & t for t in T)
        states = []
        for v, g in enumerate(groups):
            occ = sum(1 << j for j, k in enumerate(g) if (v, k + 5) in used)
            prepaid = sum(1 << j for j, k in enumerate(g) if (v, k + 5) in X)
            states.append((occ, prepaid))
        result.append((len(X) - 2 * len(P), states))
    return factors, result


def nondominated(seq):
    table = []
    for q in sorted(set(seq), reverse=True):
        if not any(all(v <= w for v, w in zip(q, p)) for p in table):
            table.append(q)
    return table


def replay(cases, prices):
    for case in cases:
        degree, rules = wingstates(case)
        factors = []
        for v, arity in enumerate(degree):
            cols = [s[v] for d, s in rules]
            if arity == 0:
                factors.append([tuple((o & ~pay).bit_count() for o, pay in cols)])
            else:
                more = []
                for p in permutations(range(arity)):

                    def change(x):
                        return sum(1 << p[j] for j in range(arity) if x >> j & 1)

                    ids = [16 * change(o) + change(pay) for o, pay in cols]
                    more.extend(tuple(row[i] for i in ids) for row in prices[arity])
                factors.append(nondominated(more))
        worst = -100
        for group in product(*factors):
            cost = min(
                rules[i][0] + sum(row[i] for row in group) for i in range(len(rules))
            )
            worst = max(worst, cost)
        assert worst <= 0
        print(
            "Roles",
            degree,
            "templates",
            len(rules),
            "maximal vectors per role",
            list(map(len, factors)),
            "worst charge",
            worst,
        )


def run(templates, prices, old=None):
    cases = json.loads(templates.read_bytes())
    classify(cases, old)
    data = {
        s: [
            tuple(map(int, row.split()))[2:]
            for row in (prices / f"prices{s}.tsv").read_text().splitlines()
        ]
        for s in (3, 4)
    }
    replay(cases, data)


if __name__ == "__main__":
    import sys

    run(*map(Path, sys.argv[1:]))
