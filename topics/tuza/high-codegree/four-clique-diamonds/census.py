"""Regenerate the ordinary Hall and quarter-debt graph classes with nauty geng."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
import gzip
from itertools import combinations, permutations
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
RIM_TYPES = {59, 62, 185, 220}
FIVE_EDGES = tuple(combinations(range(5), 2))
# Connected graphs, ordinary graphs, baseline failures, augmented vulnerabilities.
COUNTS = {
    3: (1, 1, 0, 0), 4: (3, 3, 0, 0), 5: (11, 10, 0, 0),
    6: (61, 48, 0, 0), 7: (385, 313, 0, 0), 8: (3718, 3120, 0, 3),
    9: (46711, 41516, 6, 23), 10: (753827, 700584, 15, 195),
    11: (14661872, 14019422, 63, 2096),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


@cache
def decode(code):
    require(code and all(63 <= ord(c) <= 126 for c in code), 'invalid graph6 characters')
    n = ord(code[0]) - 63
    length = n * (n - 1) // 2
    require(3 <= n <= 11 and len(code) == 1 + (length + 5) // 6, 'invalid graph6 length')
    bits = ''.join(f'{ord(c) - 63:06b}' for c in code[1:])
    require('1' not in bits[length:], 'nonzero graph6 padding')
    neighbors = [set() for _ in range(n)]
    for bit, (u, v) in zip(bits, ((u, v) for v in range(n) for u in range(v))):
        if bit == '1':
            neighbors[u].add(v)
            neighbors[v].add(u)
    require(all(2 <= len(row) <= 5 for row in neighbors), 'invalid link degrees')
    reached = {0}
    while True:
        more = reached.union(*(neighbors[v] for v in reached))
        if more == reached:
            break
        reached = more
    require(len(reached) == n, 'disconnected exceptional graph')
    return tuple(frozenset(row) for row in neighbors)


@cache
def rim_type(mask):
    edges = {e for j, e in enumerate(FIVE_EDGES) if mask >> j & 1}
    return min(sum(1 << j for j, (x, y) in enumerate(FIVE_EDGES)
                   if tuple(sorted((p[x], p[y]))) in edges) for p in permutations(range(5)))


def labelled_profile(code):
    """Direct set-union computation, independent of the streaming bit masks."""
    neighbors = decode(code)
    n = len(neighbors)
    triangles = [t for t in combinations(range(n), 3)
                 if all(b in neighbors[a] for a, b in combinations(t, 2))]
    incident = [{t for t in triangles if v in t} for v in range(n)]
    require(all(len(row) <= 5 for row in incident), f'nonordinary archived graph {code}')
    requests = [v for v, row in enumerate(incident) if len(row) == 5]
    rims = {}
    for v in requests:
        pages = sorted(neighbors[v])
        if len(pages) == 5:
            mask = sum(1 << j for j, (a, b) in enumerate(FIVE_EDGES)
                       if pages[b] in neighbors[pages[a]])
            rims[v] = rim_type(mask)
    eligible = {v for v in rims if rims[v] in RIM_TYPES}
    vulnerable = set()
    minimum = None
    for k in range(1, len(requests) + 1):
        for subset in combinations(requests, k):
            supply = len(set().union(*(incident[v] for v in subset)))
            if minimum is None or supply * minimum[1] < k * minimum[0]:
                minimum = supply, k
            affected = eligible.intersection(subset)
            if 4 * supply < 8 * k + len(affected):
                vulnerable.update(affected)
    require(minimum is not None, f'archived exceptional graph without any requests: {code}')
    return Fraction(*minimum), sum(1 << v for v in vulnerable), requests, rims


@cache
def canonical(code, mask):
    """Canonical marked adjacency matrix by equitable refinement and individualization."""
    neighbors = decode(code)
    n = len(neighbors)

    def search(partition):
        while True:
            refined = []
            for cell in partition:
                groups = {}
                for v in cell:
                    signature = tuple(len(neighbors[v].intersection(other)) for other in partition)
                    groups.setdefault(signature, []).append(v)
                refined.extend(tuple(groups[s]) for s in sorted(groups))
            if len(partition) == len(refined):
                break
            partition = refined
        for i, cell in enumerate(partition):
            if len(cell) > 1:
                # The choice of a representative in this cell may affect the
                # matrix. Minimize over every choice, including tied vertices.
                return min(search(partition[:i] + [(v,), tuple(x for x in cell if x != v)] + partition[i+1:])
                           for v in cell)
        order = [cell[0] for cell in partition]
        return sum(1 << j for j, (a, b) in enumerate(combinations(order, 2)) if b in neighbors[a])

    cells = [tuple(v for v in range(n) if not mask >> v & 1),
             tuple(v for v in range(n) if mask >> v & 1)]
    return n, mask.bit_count(), search([cell for cell in cells if cell])


def archives():
    baseline = Counter()
    vulnerable = Counter()
    ratios = Counter()
    found_rims = set()
    with (HERE / 'bad-pairs/input.jsonl').open() as rows:
        for line in rows:
            code, status, witness = json.loads(line)
            ratio, _, requests, rims = labelled_profile(code)
            require(ratio < 2, f'archived baseline exception passes Hall: {code}')
            baseline[canonical(code, 0)] += 1
            if status == 'packing':
                require(isinstance(witness, list), f'missing packing for {code}')
            else:
                require(status == 'NO' and witness is None, f'invalid baseline status for {code}')
                require(len(rims) == len(requests), f'request with fewer than five pages: {code}')
                found_rims.update(rims.values())
                ratios[ratio] += 1
    require(found_rims == RIM_TYPES, f'unexpected unremoved rim types {found_rims}')
    require(ratios == {Fraction(7, 4): 7, Fraction(11, 6): 41, Fraction(15, 8): 4, Fraction(17, 9): 2},
            f'unexpected minimum supply-to-request ratios {ratios}')
    packed = 0
    with gzip.open(HERE / 'certificates/vulnerable.jsonl.gz', 'rt') as rows:
        for line in rows:
            code, mask, witness = json.loads(line)
            ratio, computed, _, _ = labelled_profile(code)
            require(ratio >= 2 and mask != 0 and mask == computed, f'incorrect archived mask for {code}')
            require(witness is None or isinstance(witness, list), f'invalid packing field for {code}')
            if witness is None:
                require(len(decode(code)) >= 9, f'unremoved vulnerable component of order below nine: {code}')
            else:
                packed += 1
            vulnerable[canonical(code, mask)] += 1
    require(len(baseline) == sum(baseline.values()) == 84, 'wrong baseline class count')
    require(len(vulnerable) == sum(vulnerable.values()) == 2317 and packed == 1527, 'wrong vulnerable class count')
    print('Archive replay: 84 baseline classes, 54 without single-center certificates, '
          'four rim classes, minimum supply/request 7/4; 2,317 exact labelled vulnerability masks.', flush=True)
    return baseline, vulnerable


def run_order(binary, geng, order):
    with subprocess.Popen([geng, '-cq', '-d2', '-D5', str(order)], stdout=subprocess.PIPE) as generator:
        try:
            output = subprocess.run([binary, str(order)], stdin=generator.stdout, capture_output=True,
                                    text=True, check=True).stdout
        finally:
            generator.stdout.close()
        if generator.wait() != 0:
            raise RuntimeError(f'geng failed at order {order}')
    baseline = Counter()
    vulnerable = Counter()
    totals = None
    for line in output.splitlines():
        kind, *items = line.split()
        if kind == 'baseline' and len(items) == 1:
            baseline[canonical(items[0], 0)] += 1
        elif kind == 'vulnerable' and len(items) == 2:
            vulnerable[canonical(items[0], int(items[1]))] += 1
        elif kind == 'totals' and len(items) == 4 and totals is None:
            totals = tuple(map(int, items))
        else:
            raise ValueError(f'unexpected census output {line}')
    require(totals == COUNTS[order], f'wrong counts at order {order}: {totals}')
    require(sum(baseline.values()) == totals[2] and sum(vulnerable.values()) == totals[3],
            f'exceptional output disagrees with totals at order {order}')
    print(order, *totals, flush=True)
    return baseline, vulnerable


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--geng', default='geng', help='path or command name for nauty geng')
    parser.add_argument('--cxx', default='c++', help='C++20 compiler')
    args = parser.parse_args()
    expected_baseline, expected_vulnerable = archives()
    found_baseline, found_vulnerable = Counter(), Counter()
    with tempfile.TemporaryDirectory() as tmp:
        binary = str(Path(tmp) / 'ordinary-census')
        subprocess.run([args.cxx, '-std=c++20', '-O3', str(HERE / 'census.cpp'), '-o', binary], check=True)
        print('order generated ordinary baseline vulnerable', flush=True)
        for order in COUNTS:
            baseline, vulnerable = run_order(binary, args.geng, order)
            found_baseline.update(baseline)
            found_vulnerable.update(vulnerable)
    require(found_baseline == expected_baseline, 'baseline classes differ up to isomorphism')
    require(found_vulnerable == expected_vulnerable, 'marked vulnerable classes differ up to isomorphism')
    print('all', *(sum(values) for values in zip(*COUNTS.values())), flush=True)


if __name__ == '__main__':
    main()
