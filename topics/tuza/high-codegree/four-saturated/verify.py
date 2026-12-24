"""Replay the four-saturation certificate. No search heuristics are required."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import os
import subprocess
import numpy as np

if not __debug__:
    raise RuntimeError('Assertions are required')
here = Path(__file__).resolve().parent
V = range(5)
E = list(combinations(V, 2))
T = list(combinations(V, 3))


def orbit(cs):
    return min(tuple(sorted(tuple(sorted(p[i] for i in t)) for t in cs))
               for p in permutations(V))


def census(certs):
    seen = set()
    counts = Counter()
    with gzip.open(here.parent / 'five-clique-pages/classes.jsonl.gz') as f:
        for line in f:
            mask, ns, _, wit = json.loads(line)
            cs = [e for e, n in zip(E, ns) for _ in range(n)]
            cs.extend(t for i, t in enumerate(T) if mask >> i & 1)
            mult = Counter(e for t in cs for e in combinations(t, 2))
            d = sum(x == 2 for x in mult.values())
            if 1 <= d <= 3:
                counts[d, wit is None] += 1
                if wit is None:
                    seen.add(orbit(cs))
    assert counts == {(1, False): 207, (1, True): 12, (2, False): 517,
                      (2, True): 42, (3, False): 877, (3, True): 119}
    assert len(certs) == len(seen) == 173
    assert {orbit(c['contacts']) for c in certs} == seen


def incident(cs, v):
    # Return the sorted incidence masks and the corresponding contact labels.
    def slots(p):
        return sorted((sum(1 << p[u] for u in t if u != v), 5 + j)
                      for j, t in enumerate(cs) if v in t)
    pairs = min(slots(p) for p in permutations(V) if p[v] == 4)
    return tuple(zip(*pairs))


def template(c):
    cs = c['contacts']
    core = T + [(*e, 5+j) for j, t in enumerate(cs) for e in combinations(t, 2)]
    edges = set(E) | {(v, 5+j) for j, t in enumerate(cs) for v in t}
    nbs = [incident(cs, v) for v in V]
    delta, states = [], [[] for v in V]
    for P, X in c['templates']:
        assert P
        packed = set()
        for tri in P:
            assert tuple(tri) in core
            tri_edges = set(combinations(tri, 2))
            assert not packed & tri_edges
            packed.update(tri_edges)
        bought = set(map(tuple, X))
        assert len(X) == len(bought) and bought <= edges
        assert all(bought.intersection(combinations(t, 2)) for t in core)
        delta.append(len(X) - 2 * len(P))
        for v, (_, group) in enumerate(nbs):
            def proj(s):
                return sum(1 << j for j, x in enumerate(group) if (v, x) in s)
            states[v].append((proj(packed) << len(group)) | proj(bought))
    return [m for m, _ in nbs], np.array(states), np.array(delta)


def columns(mask):
    return sorted(sum(1 << i for i, x in enumerate(mask) if x >> j & 1)
                  for j in range(4))


def symmetry(mask):
    # All orientations on named contacts. Private-label changes do not alter prices.
    n = len(mask)
    for p in permutations(range(n)):
        if columns([mask[j] for j in p]) == columns(mask):
            b = np.array([sum(1 << p[i] for i in range(n) if s >> i & 1)
                          for s in range(1 << n)])
            yield ((b[:, None] << n) + b).ravel()


def project(data, coords, tool):
    costs, perms = data
    table = np.vstack([costs[:, p[coords]] for p in perms])
    rows = subprocess.check_output([tool, *map(str, table.shape)], input=table.tobytes())
    ids = np.fromstring(rows, dtype=int, sep=' ')
    assert len(ids)
    return table[ids].astype(int)


def verify_product(factors, charges):
    # Even allowing remaining centers their largest charge separately at
    # every coordinate, one successful template closes the whole branch.
    factors.sort(key=len)
    bound = charges + sum(a.max(0) for a in factors)
    loss = [a - a.max(0) for a in factors]

    def visit(level, upper):
        if np.any(upper <= 0):
            return 1
        assert level < len(factors), 'uncovered product'
        total = 1
        for b in upper + loss[level]:
            if np.all(b > 0):
                total += visit(level+1, b)
        return total
    return visit(0, bound)


def main(tmp):
    certs = json.loads((here / 'templates.json').read_text())
    census(certs)
    systems = [template(c) for c in certs]
    print(len(systems), 'residual cases,', sum(len(d) for _, _, d in systems),
          'templates. All core packings and covers verified.', flush=True)
    for name in ('domain', 'prices', 'maxima'):
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3',
                        here / (name + '.cpp'), '-o', tmp / name], check=True)
    data = {}
    for mask in sorted({t for ts, _, _ in systems for t in ts}):
        args = list(map(str, mask))
        dom = subprocess.run([tmp / 'domain', *args], check=True, capture_output=True)
        count = len(dom.stdout.splitlines())
        assert count > 0
        pr = subprocess.check_output([tmp / 'prices', *args], input=dom.stdout)
        costs = np.frombuffer(pr, dtype=np.int8).reshape(count, 4**len(mask))
        syms = list(symmetry(mask))
        data[mask] = costs, syms
        print(mask, dom.stderr.decode().strip(), len(syms), 'orientations', flush=True)
    for i, (types, states, d) in enumerate(systems, 1):
        factors = [project(data[t], x, tmp / 'maxima') for t, x in zip(types, states)]
        sizes = list(map(len, factors))
        nodes = verify_product(factors, d)
        print(i, len(d), sizes, nodes, flush=True)
    print('All simultaneous products covered.')


if __name__ == '__main__':
    with TemporaryDirectory() as d:
        main(Path(d))
