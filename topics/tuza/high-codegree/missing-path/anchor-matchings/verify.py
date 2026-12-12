"""Check both hard pairs using only the Python standard library and a C++20 compiler."""
import argparse
from collections import defaultdict
from itertools import combinations, product
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CENTERS = {0, 1, 4}
EDGES = tuple(combinations(range(5), 2))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def boundary(vertices):
    return set(combinations(sorted(vertices), 2))


def house_pair(sites):
    """Decode the original catalogue's (private edge mask, five incidence masks)."""
    missing = {(2, 3), (3, 4), (4, 5), (5, 6)}
    edges = boundary(range(7)) - missing
    for center, (mask, *incidence) in enumerate(sites):
        first = 7 + 5 * center
        present = set()
        for j, (u, v) in enumerate(EDGES):
            if mask & (1 << j):
                edges.add((first + u, first + v))
                present.update((first + u, first + v))
        for j, parents in enumerate(incidence):
            for u in range(5):
                if parents & (1 << u):
                    edges.add((2 + j, first + u))
                    present.add(first + u)
        edges.update((center, u) for u in present)
    return edges


def neighbors(edges, v):
    return {b if a == v else a for a, b in edges if v in (a, b)}


def check_signature(edges, anchors, record):
    packing = [tuple(t) for t in record['P']]
    selected = set(map(tuple, record['X']))
    require(len(selected) == len(record['X']), 'repeated selected edge')
    used = set()
    for t in packing:
        require(len(set(t)) == 3 and CENTERS.intersection(t), 'invalid packed triple')
        triangle = boundary(t)
        require(triangle <= edges and used.isdisjoint(triangle), 'invalid packing')
        used.update(triangle)
    require(selected <= edges, 'unknown selected edge')
    require(all(CENTERS.intersection(e) for e in used - selected), 'unselected packed rim')
    for c in CENTERS:
        for a, b in combinations(sorted(neighbors(edges, c)), 2):
            if (a, b) in edges:
                require(selected.intersection(boundary((a, b, c))), 'uncovered old centered triangle')
    spokes = [tuple(sorted((4, a))) for a in anchors]
    occupied = sum(1 << j for j, e in enumerate(spokes) if e in used)
    paid = sum(1 << j for j, e in enumerate(spokes) if e in selected)
    deficit = len(selected) - 2 * len(packing)
    require([occupied, paid, deficit] == record['signature'], 'wrong derived signature')
    return occupied, paid, deficit


def run_case(binary, key, sites):
    base = house_pair(sites)
    old = neighbors(base, 4)
    require(len(old) == 8 and {0, 1} <= old, 'wrong pivot')
    anchors = sorted(old - {0, 1})
    crosses = list(product([a for a in anchors if 7 <= a <= 11], [a for a in anchors if 12 <= a <= 16]))
    require(len(crosses) == 4, 'wrong private-parent groups')
    records = defaultdict(list)
    for line in (HERE / f'{key}.jsonl').read_text().splitlines():
        record = json.loads(line)
        records[record['r']].append(record)
    require(set(records) == set(range(16)), 'missing cross-edge pattern')
    total = 0
    for mask, row in sorted(records.items()):
        graph = base | {e for j, e in enumerate(crosses) if mask & (1 << j)}
        degrees = [len(neighbors(graph, a) & neighbors(graph, 4)) for a in anchors]
        lower = [max(0, 2 - k) for k in degrees]
        upper = [5 - k for k in degrees]
        signatures = [check_signature(graph, anchors, rec) for rec in row]
        data = '\n'.join(' '.join(map(str, v)) for v in (lower, upper, *signatures)) + '\n'
        proc = subprocess.run([str(binary)], input=data, text=True, capture_output=True, check=True)
        count, gaps = map(int, proc.stdout.split())
        require(gaps == 0, f'case {key} pattern {mask}: {gaps} uncovered completions')
        total += count
    require(total == 2_008_577, 'unexpected total number of degree-bounded representatives')
    print(f'pair {key}: 16 patterns, {sum(map(len, records.values()))} templates, {total:,} completions, zero gaps')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--catalogue', type=Path, help='compare the two named rows to the full original house survivor catalogue')
    parser.add_argument('--cxx', default='c++', help='C++20 compiler')
    args = parser.parse_args()
    pairs = json.loads((HERE / 'pairs.json').read_text())
    require(set(pairs) == {'1481', '1586'}, 'unexpected pair set')
    if args.catalogue:
        source = json.loads(args.catalogue.read_text())
        for key, row in pairs.items():
            require(source[int(key)] == row, 'the original indexed row differs')
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / 'check-local'
        subprocess.run([args.cxx, '-std=c++20', '-O3', str(HERE / 'check-local.cpp'), '-o', str(binary)], check=True)
        for key, sites in sorted(pairs.items()):
            run_case(binary, key, sites)


if __name__ == '__main__':
    main()
