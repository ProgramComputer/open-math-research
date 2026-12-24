"""Independent verification of five-cliques with a prescribed number of edges in five triangles."""
from collections import Counter, defaultdict
import gzip
from itertools import combinations, permutations, product
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
import argparse

if not __debug__:
    raise RuntimeError("Assertions are required")

here = Path(__file__).resolve().parent
C = range(5)
E = tuple(combinations(C, 2))
K = tuple(combinations(C, 3))
interior = {t: frozenset(combinations(t, 2)) for t in K}


def pairs_of(contacts):
    return Counter(e for t in contacts for e in combinations(t, 2))


def relabels(contacts):
    return {tuple(sorted(tuple(sorted(p[v] for v in t)) for t in contacts))
            for p in permutations(C)}


def labeled(limit):
    """Choose triples and saturated pairs, then spend remaining capacities."""
    for mask in range(1 << len(K)):
        triples = [t for j, t in enumerate(K) if mask >> j & 1]
        used = pairs_of(triples)
        if max(used.values(), default=0) > 2:
            continue
        forced = {e for e in E if used[e] == 2}
        remaining = [e for e in E if e not in forced]
        for n in range(max(1, len(forced)), limit + 1):
            for add in combinations(remaining, n - len(forced)):
                base = triples + [e for e in add for _ in range(2 - used[e])]
                options = [e for e in remaining if e not in add and not used[e]]
                for flags in product((0, 1), repeat=len(options)):
                    cs = base + [e for e, flag in zip(options, flags) if flag]
                    if all(sum(i in t for t in cs) <= 7 for i in C):
                        yield tuple(sorted(cs))


def pages(cs):
    """Use two clique triangles, pages on remaining edges and four clique purchases."""
    supports = [set(combinations(t, 2)) for t in cs]
    purchases = [{e for e in E if (e[0] in side) == (e[1] in side)} for side in E]
    for a, b in combinations(interior.values(), 2):
        if a & b:
            continue
        left = sorted(set(E) - a - b)
        choices = [[None] + [j for j, s in enumerate(supports) if e in s]
                   for e in left]
        for picks in product(*choices):
            assigned = {j for j in picks if j is not None}
            if len(assigned) + picks.count(None) != len(left):
                continue
            # Assigned exterior vertices buy both page spokes. Each other
            # vertex demands purchases on all packed edges in its support.
            packed = a | b | {e for e, j in zip(left, picks) if j is not None}
            need = set().union(*(s & packed for j, s in enumerate(supports)
                                 if j not in assigned))
            if any(need <= x for x in purchases):
                return True
    return False


def census(cases, limit):
    todo = set(labeled(limit))
    count = len(todo)
    checks = {}
    while todo:
        orbit = relabels(todo.pop())
        sample = min(orbit)
        assert len(todo & orbit) + 1 == len(orbit)
        todo -= orbit
        checks[sample] = (len(orbit), pages(sample))
    previous = {}
    with gzip.open(here.parents[1] / 'five-clique-pages/classes.jsonl.gz') as stream:
        for line in stream:
            mask, counts, n, witness = json.loads(line)
            cs = [e for e, m in zip(E, counts) for _ in range(m)]
            cs += [t for j, t in enumerate(K) if mask >> j & 1]
            if 1 <= list(pairs_of(cs).values()).count(2) <= limit:
                key = min(relabels(cs))
                assert key not in previous
                previous[key] = (n, witness is not None)
    assert checks == previous
    residual = {k for k, (_, ok) in checks.items() if not ok}
    assert residual == {min(relabels(d['contacts'])) for d in cases}
    assert len(residual) == len(cases)
    print(count, 'labeled families,', len(checks), 'orbits,', len(cases),
          'residual orbits,', sum(checks[k][0] for k in residual),
          'residual labeled families', flush=True)


def setup(case):
    contacts = dict(enumerate(map(tuple, case['contacts']), 5))
    assert case['templates'] and all(t in E or t in K for t in contacts.values())
    core = set(K) | {(*e, u) for u, t in contacts.items() for e in combinations(t, 2)}
    edges = {e for t in core for e in combinations(t, 2)}
    costs = []
    rules = []
    for triangles, cover in case['templates']:
        packed = Counter(e for t in triangles for e in combinations(t, 2))
        bought = set(map(tuple, cover))
        assert triangles and set(map(tuple, triangles)) <= core
        assert max(packed.values()) == 1 and bought <= edges and len(bought) == len(cover)
        assert all(bought.intersection(combinations(t, 2)) for t in core)
        costs.append(len(bought) - 2 * len(triangles))
        rules.append((packed, bought))
    centers = []
    for i in C:
        # Name the remaining four clique vertices. Slot masks indicate
        # their edges to the contacts of this center.
        orders = (sorted((sum(1 << p[v] for v in t if v != i), u)
                           for u, t in contacts.items() if i in t)
                    for p in permutations(C) if p[i] == 4)
        order = min(orders, key=lambda seq: [m for m, _ in seq])
        shape = tuple(mask for mask, _ in order)

        def spoke_mask(s):
            return sum(1 << j for j, (_, v) in enumerate(order) if (i, v) in s)

        centers.append((shape, [(spoke_mask(o), spoke_mask(f)) for o, f in rules]))
    return costs, centers


def exchangeable(shape):
    incidence = shape + (0,) * (7 - len(shape))
    signatures = {tuple(sum(1 << p[v] for v in range(4) if s >> v & 1)
                        for s in incidence) for p in permutations(range(4))}
    return [p for p in permutations(range(7))
            if tuple(incidence[j] for j in p) in signatures]


def collect(systems, exe):
    requested = defaultdict(set)
    for _, centers in systems:
        for shape, queries in centers:
            requested[shape].add(tuple(sorted(set(queries))))
    data = {}
    for shape in sorted(requested):
        groups = sorted(requested[shape])
        qs = sorted({q for group in groups for q in group})
        perms = exchangeable(shape)
        text = [shape + (0,) * (7 - len(shape)), (len(perms), len(qs)), *perms, *qs]
        text.append((len(groups),))
        text.extend((len(g), *(qs.index(q) for q in g)) for g in groups)
        params = ''.join(' '.join(map(str, row)) + '\n' for row in text)
        rows = iter(subprocess.check_output([exe], input=params, text=True).splitlines())
        total, admitted, reduced, retained = map(int, next(rows).split())
        assert total == 1 << 21 and admitted == reduced + retained and retained
        for g in groups:
            vectors = [tuple(map(int, next(rows).split())) for _ in range(int(next(rows)))]
            assert vectors and all(len(v) == len(g) for v in vectors)
            data[shape, g] = vectors
        assert not list(rows)
        print(shape, 'admissible, reduced, retained', admitted, reduced, retained,
              'queries', len(qs), flush=True)
    return data


def cover(costs, factors):
    factors.sort(key=len)
    tail = [[0] * len(costs) for _ in range(len(factors) + 1)]
    for i in reversed(range(len(factors))):
        tail[i] = [a + max(col) for a, col in zip(tail[i+1], zip(*factors[i]))]

    def visit(i, row):
        # One template covers every completion of this prefix.
        if any(x + y <= 0 for x, y in zip(row, tail[i])):
            return 1
        assert i < len(factors), row
        return sum(visit(i+1, [x + y for x, y in zip(row, v)]) for v in factors[i])

    return visit(0, costs)


def verify(systems, data):
    products = blocks = 0
    for j, (costs, centers) in enumerate(systems, 1):
        factors = []
        for shape, queries in centers:
            group = tuple(sorted(set(queries)))
            idx = [group.index(q) for q in queries]
            factors.append([tuple(v[k] for k in idx) for v in data[shape, group]])
        print('Case', j, 'templates', len(costs), 'maximal vectors',
              *map(len, factors), flush=True)
        products += math.prod(map(len, factors))
        blocks += cover(costs, factors)
    print(products, 'maximal products covered in', blocks, 'blocks')


if __name__ == '__main__':
    cases = json.loads((here.parent / 'templates.json').read_text())
    cli = argparse.ArgumentParser()
    cli.add_argument('limit', nargs='?', type=int, default=3, choices=range(1, 11))
    census(cases, cli.parse_args().limit)
    systems = list(map(setup, cases))
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder) / 'review'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3',
                        here / 'check.cpp', '-o', exe], check=True)
        verify(systems, collect(systems, exe))
