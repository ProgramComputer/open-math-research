"""Check the ambient reductions for the site pairs having no two-center template."""
from functools import lru_cache
from itertools import combinations, permutations, product
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'changing-centers'))
from verify import certificate_conditions, covered_domain, edges

ABSENT = {(2, 3), (2, 4), (2, 5), (5, 6)}
PRIVATE_PAIRS = tuple(combinations(range(5), 2))


def flip(site):
    graph, a, b, c, d, e = site
    return graph, a, c, b, d, e


@lru_cache(None)
def canonical_site(site):
    graph, *parents = site
    images = []
    for p in permutations(range(5)):
        image = sum(1 << PRIVATE_PAIRS.index(tuple(sorted((p[a], p[b]))))
                    for j, (a, b) in enumerate(PRIVATE_PAIRS) if graph >> j & 1)
        contacts = tuple(sum(1 << p[j] for j in range(5) if q >> j & 1) for q in parents)
        images.append((image, *contacts))
    return min(images)


def canonical_pair(first, second):
    return min(tuple(sorted(map(canonical_site, pair)))
               for pair in [(first, second), (flip(first), flip(second))])


def fixed_graph(sites):
    fixed = edges(range(7)) - ABSENT
    for i, (graph, *parents) in enumerate(sites):
        offset = 7 + 5 * i
        for j, (a, b) in enumerate(PRIVATE_PAIRS):
            if graph >> j & 1:
                fixed.update([(i, a + offset), (i, b + offset), (a + offset, b + offset)])
        for tip, mask in enumerate(parents, start=2):
            for a in range(5):
                if mask >> a & 1:
                    fixed.update([(i, a + offset), (tip, a + offset)])
    return fixed


def prior_exclusion(graph):
    adj = [set() for _ in range(19)]
    for a, b in graph:
        adj[a].add(b)
        adj[b].add(a)
    if any(len(n) > 11 for n in adj):
        return 'degree'
    common = [(a, b, adj[a] & adj[b]) for a, b in graph]
    if any(len(c) > 5 for _, _, c in common):
        return 'book'
    if any(len(c) == 5 and len(edges(c) & graph) > 6 for _, _, c in common):
        return 'five'
    for a, b, c in common:
        for third in c:
            rest = c & adj[third]
            if len(rest) >= 4 and len(edges(rest) & graph) >= 2:
                return 'triangle'
    return None


def catalogue(sites, exceptional_path):
    from collections import Counter
    pairs = set()
    for line in exceptional_path.read_text().splitlines():
        i, j, h = map(int, line.split())
        if h not in (0, 1) or min(i, j) < 0 or max(i, j) >= len(sites):
            raise ValueError('pair index')
        pairs.add(canonical_pair(sites[i], flip(sites[j]) if h else sites[j]))
    results = {pair: prior_exclusion(fixed_graph(pair)) for pair in pairs}
    print('Unordered pair orbits and reasons:', Counter(results.values()))
    return {pair for pair, reason in results.items() if reason is None}


def check_group(sites, k, records):
    fixed = fixed_graph(sites)
    old = [v for v in range(17) if tuple(sorted((2, v))) in fixed]
    fresh = list(range(17, 17 + k))
    if len(old) != 9 or any(sum(v in e for e in fixed) != 11 for v in (0, 1)):
        raise ValueError('pivot or center degree')
    fixed.update((2, v) for v in fresh)
    optional = set(product([v for v in old if 7 <= v <= 11], [v for v in old if v >= 12]))
    optional.update((v, w) for v in old if v > 1 for w in fresh)
    optional.update(edges(fresh))
    optional = sorted(optional)
    positions = {e: i for i, e in enumerate(optional)}
    upper = fixed | set(optional)
    triangles = [edges(t) for t in combinations(range(17 + k), 3) if edges(t) <= upper]
    boxes = set()
    for record in records:
        if 'impossible' in record:
            forbidden_subgraph = set(map(tuple, record['impossible']))
            if not forbidden_subgraph <= upper or not prior_exclusion(forbidden_subgraph):
                raise ValueError('invalid structural exclusion')
            boxes.add((sum(1 << positions[e] for e in forbidden_subgraph - fixed), 0))
        else:
            witness = dict(packing=record['S'], selected=record['X'])
            boxes.add(certificate_conditions(witness, fixed, positions, triangles))
    return covered_domain(fixed, optional, old + fresh, boxes), len(boxes)


def check_all(expected=None):
    sites = [tuple(map(tuple, row)) for row in json.loads((HERE / 'certificates/residual-sites.json').read_text())]
    if len(sites) != len(set(sites)) or (expected is not None and set(sites) != expected):
        raise ValueError('residual site catalogue mismatch')
    total = 0
    witnesses = 0
    for index, pair in enumerate(sites):
        with gzip.open(HERE / 'certificates' / f'pair-{index:02}.jsonl.gz', 'rt') as inp:
            count = 0
            for k in range(3):
                size = int(next(inp))
                if size <= 0:
                    raise ValueError('empty group')
                n, w = check_group(pair, k, (json.loads(next(inp)) for _ in range(size)))
                count += n
                witnesses += w
            if inp.readline():
                raise ValueError('trailing certificates')
            print(f'pair {index}: {count:,} labelled assignments covered', flush=True)
            total += count
    print(f'{total:,} admissible assignments, {witnesses:,} distinct conditions within groups')
    return total, witnesses


if __name__ == '__main__':
    check_all()
