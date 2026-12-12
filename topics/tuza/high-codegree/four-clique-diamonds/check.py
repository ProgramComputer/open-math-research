"""Check the weighted Hall inequalities and the finite reductions for the diamond selection."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import gzip
import json
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
HIGH = HERE.parent
DATA = HERE / 'certificates'
BAD = runpy.run_path(str(HERE / 'bad-pairs/verify.py'))
FIVE = BAD['FIVE']
RIMS = (59, 62, 185, 220)
require = BAD['require']
boundary = BAD['edges_in']
neighbors = BAD['neighborhood']
edge_images = BAD['edge_images']
force_graph = BAD['forced']
packing = BAD['verify_certificate']


def tight_link(site):
    edges = {(0, i) for i in range(1, 6)}
    edges.update((i, j) for i in (1, 2, 3) for j in (4, 5))
    mask, *tips = site
    edges.update((i+6, j+6) for k, (i, j) in enumerate(FIVE) if mask >> k & 1)
    edges.update((t, i+6) for t, contact in enumerate(tips, 1)
                 for i in range(5) if contact >> i & 1)
    return edges


def rooted_key(edges, n, peer):
    shared = sorted(neighbors(edges, peer))
    if len(shared) != 5:
        return None
    rim = sum(1 << k for k, (a, b) in enumerate(FIVE) if (shared[a], shared[b]) in edges)
    least, orientations = edge_images(rim)
    if least not in RIMS:
        return None
    private = sorted(set(range(n)) - {peer} - set(shared))
    sites = [BAD['unlabelled_site'](edges, private, [shared[i] for i in order])
             for order in orientations]
    return least, min(sites)


def local_profile(edges, n, tight=False):
    triangles = [boundary(t) for t in combinations(range(n), 3) if boundary(t) <= edges]
    incidences = [sum(1 << k for k, t in enumerate(triangles)
                      if any(u in e for e in t)) for u in range(n)]
    candidates = [u for u, col in enumerate(incidences) if col.bit_count() == 5]
    if tight:
        require(incidences[0].bit_count() == 6, 'root missing its six cliques')
        require(all(col.bit_count() <= 5 for col in incidences[1:]), 'two tight spokes')
    else:
        require(all(col.bit_count() <= 5 for col in incidences), 'nonordinary link')
    roles = {u: rooted_key(edges, n, u) for u in candidates}
    weak = False
    exposed = set()
    for k in range(len(candidates)+1):
        for chosen in combinations(candidates, k):
            hit = 0
            for u in chosen:
                hit |= incidences[u]
            eligible = {u for u in chosen if roles[u] is not None}
            for root in (False, True) if tight else (False,):
                supply = (hit | (incidences[0] if root else 0)).bit_count()
                baseline = 2*k + 6*int(root)
                weak |= supply < baseline
                if not tight:
                    require(4*supply >= 7*k, 'quarter transfer insufficient at ordinary link')
                if 4*supply < 4*baseline + len(eligible):
                    exposed.update(eligible)
    return weak, exposed, roles


def add_roles(groups, vertices, roles):
    for u in vertices:
        if roles[u] is not None:
            rim, row = roles[u]
            groups[rim].add(row)


def ordinary_roles():
    bad, ordinary = defaultdict(set), defaultdict(set)
    sources = [json.loads(line) for line in (HERE / 'bad-pairs/input.jsonl').read_text().splitlines()]
    for code, status, _ in sources:
        if status != 'NO':
            continue
        n, edges = BAD['graph_from_graph6'](code)
        weak, _, roles = local_profile(edges, n)
        require(weak and all(row is not None for row in roles.values()), 'bad rim domain')
        add_roles(bad, roles, roles)
    with gzip.open(DATA / 'vulnerable.jsonl.gz', 'rt') as stream:
        seen = set()
        for line in stream:
            code, mask, witness = json.loads(line)
            require(code not in seen, 'duplicate ordinary link')
            seen.add(code)
            n, edges = BAD['graph_from_graph6'](code)
            weak, exposed, roles = local_profile(edges, n)
            require(not weak and exposed and mask == sum(1 << u for u in exposed),
                    'vulnerable spokes differ from local Hall check')
            if witness is None:
                add_roles(ordinary, exposed, roles)
            else:
                cone = edges | {(v, n) for v in range(n)}
                packing(cone, *witness, centers={n}, saturation=True)
    require(len(seen) == 2317, 'ordinary transfer census size')
    return bad, ordinary


def tight_roles():
    with gzip.open(DATA / 'tight-sites.json.gz', 'rt') as stream:
        sites = {tuple(row) for row in json.load(stream)}
    excluded = set()
    groups = defaultdict(set)
    for row in sites:
        weak, exposed, roles = local_profile(tight_link(row), 11, tight=True)
        if weak:
            excluded.add(row)
        else:
            add_roles(groups, exposed, roles)
    require(len(sites) == 10482 and len(excluded) == 3, 'tight site census')
    records = json.loads((DATA / 'tight-exclusions.json').read_text())
    expected = {}
    for i, pair, packed, selected in records:
        require(i not in expected and any(tuple(r) in excluded for r in pair), 'tight exclusion key')
        expected[i] = pair
        rim = sum(1 << k for k, (a, b) in enumerate(FIVE) if (a < 3) != (b < 3))
        packing(force_graph((rim, *pair)), packed, selected, centers={0, 1})
    require(len(expected) == 4, 'tight pair count')
    return groups, sites, excluded, expected


@cache
def orientations(rim, row):
    return {BAD['min_private']((row[0], *(row[k+1] for k in p)))
            for p in edge_images(rim)[1]}


def check_pairs(kind, left, right):
    total = Counter()
    for rim in RIMS:
        first = sorted(left[rim])
        second = sorted(set.union(*(orientations(rim, r) for r in right[rim])))
        path = DATA / f'{kind}-{rim}.jsonl.gz'
        with gzip.open(path, 'rt') as stream:
            current = json.loads(next(stream))
            rims = [e for k, e in enumerate(FIVE) if rim >> k & 1]
            base = [2 + len(neighbors(set(rims), a) & neighbors(set(rims), b)) for a, b in rims]
            def extra(row):
                return [(row[1+a] & row[1+b]).bit_count() for a, b in rims]
            right_counts = [extra(s) for s in second]
            for i, a in enumerate(first):
                budgets = [5-u-v for u, v in zip(base, extra(a))]
                for j, b in enumerate(second):
                    if any(u > v for u, v in zip(right_counts[j], budgets)):
                        total['book'] += 1
                        continue
                    index = i*len(second)+j
                    require(current and current[0] == index, 'certificate missing or out of order')
                    packing(force_graph((rim, a, b)), current[1], current[2], centers={0, 1})
                    total['literal'] += 1
                    line = stream.readline()
                    current = json.loads(line) if line else None
            require(current is None and not stream.readline(), 'unexpected extra record')
    print(kind, dict(total), flush=True)
    return total


def regenerate(cxx, sites, exclusions, expected):
    sys.path.insert(0, str(HIGH / 'tight-edge-matching'))
    from review.catalogue import MISSING, known_graph, adjacent_spokes, check as catalogue
    sys.path.insert(0, str(HIGH / 'missing-fork'))
    from replay import compare_sites

    def inspect(live):
        actual_sites = set()
        actual_exclusions = {}
        pairs = 0
        for i, pair in enumerate(live):
            adj = known_graph(pair)
            if min(adj[c].bit_count() for c in (0, 1)) < 11 or adjacent_spokes(adj):
                continue
            pairs += 1
            actual_sites.update(pair)
            if any(s in exclusions for s in pair):
                actual_exclusions[i] = [list(s) for s in pair]
        require(pairs == 98321 and sites == actual_sites and expected == actual_exclusions,
                'tight sites or excluded pairs differ from upstream domain')
    with TemporaryDirectory(prefix='tuza-diamonds-') as directory:
        tmp = Path(directory)
        compare_sites(cxx, tmp, 'triangle_edge', sorted(MISSING),
                      HIGH / 'tight-edge-matching/certificates/core-templates.txt.gz')
        catalogue(tmp / 'sites.txt', tmp / 'exceptions.txt', None, inspect_survivors=inspect)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cxx', default='c++')
    parser.add_argument('--local-only', action='store_true', help='use the archived 10,482 tight sites')
    args = parser.parse_args()
    if not __debug__:
        parser.error('enable assertions')
    BAD['main']()
    bad, ordinary = ordinary_roles()
    tight, sites, exclusions, expected = tight_roles()
    counts = check_pairs('ordinary', bad, ordinary) + check_pairs('tight', bad, tight)
    require(counts['literal'] == 205314, 'incorrect weighted reduction count')
    if not args.local_only:
        regenerate(args.cxx, sites, exclusions, expected)
    print('All weighted Hall obstructions excluded.')
