"""Replay the full saturated family with one previously regenerated tight-edge catalogue."""
import argparse
from collections import Counter
import gzip
from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SLOTS = tuple(combinations(range(5), 2))
TRIPLE = {2, 3, 4}


def require(test, explanation):
    if not test:
        raise ValueError(explanation)


def edges_of(vertices):
    return set(combinations(sorted(vertices), 2))


def graph(rows):
    edges = {(0, 1)} | {(v, t) for v in (0, 1) for t in range(2, 7)}
    edges.update((a, b) for a in TRIPLE for b in (5, 6))
    for u, (internal, *contact) in enumerate(rows):
        start = 7 + 5*u
        edges.update((start+i, start+j) for bit, (i, j) in enumerate(SLOTS) if internal & (1 << bit))
        edges.update((t, start+j) for t, mask in enumerate(contact, 2) for j in range(5) if mask & (1 << j))
        private = {v for e in edges for v in e if start <= v < start+5}
        edges.update((u, v) for v in private)
    return edges


def adjacency(edges):
    adj = [set() for _ in range(17)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj


def family(rows):
    # Each qualifying hub has one private neighbor in each of the two full
    # endpoint links. Compare its incidence with the shared opposite part.
    candidates = []
    for z in (5, 6):
        contacts = []
        for row in rows:
            parent = row[z-1]
            if parent.bit_count() != 1:
                break
            contacts.append({t for t in TRIPLE if parent & row[t-1]})
        if (len(contacts) == 2 and not contacts[0] & contacts[1]
                and sorted(map(len, contacts)) == [1, 2]):
            candidates.append(z)
    return candidates


def classify(rows):
    cases = {}
    adjacent = []
    for number, pair in enumerate(rows):
        hubs = family(pair)
        if not hubs:
            continue
        edges = graph(pair)
        adj = adjacency(edges)
        if any(len(adj[u]) != 11 for u in (0, 1)):
            continue
        if any(len(edges_of(adj[u] & adj[v]) & edges) == 6
               for u in (0, 1) for v in adj[u] - {0, 1}):
            adjacent.append(number)
        else:
            cases[number] = hubs
    return cases, adjacent


def literal(edges, selected, packing, centers, *, full_cover):
    selected = [tuple(e) for e in selected]
    x = set(selected)
    require(len(x) == len(selected) and x <= edges, 'invalid cover edges')
    require(packing, 'empty packing')
    used = set()
    for t in packing:
        e = edges_of(t)
        require(len(set(t)) == len(t) == len(e) == 3 and e <= edges and not (used & e),
                'invalid packing triangle')
        used.update(e)
    require(all(centers & set(e) for e in used - x), 'unknown packed rim without payment')
    adj = adjacency(edges)
    for c in centers:
        for a, b in combinations(sorted(adj[c]), 2):
            if (a, b) not in edges:
                continue
            t = edges_of((a, b, c))
            if full_cover or t & (used - x):
                require(t & x, 'uncovered marked triangle')
    return used, x


def old_input(number, rows, z, cross, records):
    e = graph(rows)
    adj = adjacency(e)
    anchors = sorted(adj[z] - {0, 1})
    parents = [a for a in anchors if a >= 7]
    require(len(anchors) == 5 and len(parents) == 2, 'wrong anchor count')
    if cross:
        e.add(tuple(parents))
        adj = adjacency(e)
    require(all(len(adj[u] & adj[v]) <= 5 for u, v in e), 'already excessive book')
    signatures = set()
    for w in records:
        used, x = literal(e, w['X'], w['P'], {0, 1, z}, full_cover=True)
        spokes = [tuple(sorted((z, a))) for a in anchors]
        b = sum(1 << j for j, s in enumerate(spokes) if s in used)
        f = sum(1 << j for j, s in enumerate(spokes) if s in x)
        d = len(x) - 2*len(w['P'])
        require([b, f, d] == w['signature'], 'wrong packing signature')
        signatures.add((b, f, d))
    require(signatures, 'empty witness collection')
    fields = [number, cross, z, *(sum(1 << v for v in ns) for ns in adj),
              *anchors, len(signatures), *(v for s in sorted(signatures) for v in s)]
    return ' '.join(map(str, fields)) + '\n'


def read_records(path):
    with gzip.open(path, 'rt') as stream:
        yield from map(json.loads, stream)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--survivors', type=Path, required=True, help='sorted 100,119 tight-edge survivor pairs')
    p.add_argument('--cxx', default='c++')
    a = p.parse_args()
    catalogue = json.loads(a.survivors.read_text())
    require(len(catalogue) == 100119, 'unexpected predecessor catalogue')
    cases, adjacent = classify(catalogue)
    require(len(cases) == 4170 and len(adjacent) == 6, 'unexpected full-degree isolated family')
    seen = set()
    for number, rows, packing, x in read_records(HERE/'two-centers.jsonl.gz'):
        require(number in cases and number not in seen and rows == catalogue[number], 'two-center key mismatch')
        require(len(x) <= 2*len(packing), 'two-center budget')
        literal(graph(rows), x, packing, {0, 1}, full_cover=False)
        seen.add(number)
    print(len(cases), 'isolated full-degree pairs,', len(adjacent), 'adjacent pairs,',
          len(seen), 'two-center certificates', flush=True)
    require(len(seen) == 4142, 'wrong two-center count')
    requests = []
    keys = set()
    for number, rows, hub, cross, bank in read_records(HERE/'three-centers.jsonl.gz'):
        require(number in cases and number not in seen and rows == catalogue[number], 'three-center key mismatch')
        require(hub in cases[number] and cross in (0,1) and (number,cross) not in keys, 'three-center stratum')
        keys.add((number,cross))
        requests.append(old_input(number, rows, hub, cross, bank))
    require(keys == {(i,cross) for i in set(cases)-seen for cross in (0,1)}, 'missing cross stratum')
    with tempfile.TemporaryDirectory() as td:
        checker = Path(td)/'extensions'
        subprocess.run([a.cxx, '-O3', '-std=c++20', str(HERE/'extensions.cpp'), '-o', str(checker)], check=True)
        result = subprocess.run([checker], input=''.join(requests), capture_output=True, text=True, check=True)
    totals = Counter()
    checked = set()
    for line in result.stdout.splitlines():
        number, cross, signatures, count, excluded, gaps = map(int, line.split())
        require((number,cross) in keys-checked and signatures > 0 and count > 0, 'incomplete extension replay')
        require(gaps == 0, 'uncovered completion: ' + result.stderr)
        checked.add((number,cross))
        totals.update(signatures=signatures, completions=count, excessive_book=excluded)
    require(checked == keys, 'missing completion census')
    print(len(keys), 'strata:', dict(totals), flush=True)


if __name__ == '__main__':
    main()
