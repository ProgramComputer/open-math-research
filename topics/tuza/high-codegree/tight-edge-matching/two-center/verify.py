"""Check the literal two-center reductions and their original catalogue orientations."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
TRIPLE = frozenset((2, 3, 4))
PAIR = frozenset((5, 6))
FIVE_EDGES = tuple(combinations(range(5), 2))
ELSEWHERE = (413, 4216, 14078, 14144, 14256, 26443, 26625, 28132)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def boundary(vertices):
    return set(combinations(sorted(vertices), 2))


def graph(sites):
    edges = {(0, 1)} | {(c, t) for c in (0, 1) for t in TRIPLE | PAIR}
    edges.update((x, y) for x in TRIPLE for y in PAIR)
    for c, (mask, *contacts) in enumerate(sites):
        first = 7 + 5*c
        private = set()
        for bit, (p, q) in enumerate(FIVE_EDGES):
            if mask & (1 << bit):
                private.update((first+p, first+q))
                edges.add((first+p, first+q))
        for t, contact in enumerate(contacts, 2):
            for p in range(5):
                if contact & (1 << p):
                    private.add(first+p)
                    edges.add((t, first+p))
        edges.update((c, p) for p in private)
    return edges


def neighbors(edges, v):
    return {b if a == v else a for a, b in edges if v in (a, b)}


@lru_cache(None)
def tight_spokes_at_site(row):
    # In this one-center link, 0 is the other original center, 1..5 are
    # the five original common neighbors and 6..10 the private slots.
    adj = [0]*11
    def join(u,v):
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    for t in range(1,6):
        join(0,t)
    for x in range(1,4):
        for y in (4,5):
            join(x,y)
    for j,(u,v) in enumerate(FIVE_EDGES):
        if row[0] & (1 << j):
            join(6+u,6+v)
    for t,mask in enumerate(row[1:],1):
        for j in range(5):
            if mask & (1 << j):
                join(t,6+j)
    return tuple(t for t in range(1,11) if adj[t].bit_count()==5 and
                 sum((adj[q] & adj[t]).bit_count() for q in range(11) if adj[t] & (1 << q))==12)


def count_geometry(edges):
    adj = {v: neighbors(edges, v) for v in set().union(*edges)}
    require(adj[0] & adj[1] == TRIPLE | PAIR, 'wrong pages at the original edge')
    require(edges & boundary(TRIPLE | PAIR) == {(x, y) for x in TRIPLE for y in PAIR}, 'wrong common graph')
    tip = private = 0
    for c in (0,1):
        for t in adj[c] - {1-c}:
            common = adj[c] & adj[t]
            inside = edges & boundary(common)
            if len(common) != 5 or len(inside) != 6:
                continue
            if t in TRIPLE | PAIR:
                tip += 1
            else:
                private += 1
    return tip, private


PRIVATE_PERMS = tuple(permutations(range(5)))
TIP_PERMS = tuple(p + q for p in permutations(range(3)) for q in permutations((3, 4)))
PRIVATE_MASKS = tuple(tuple(sum(1 << p[j] for j in range(5) if m & (1 << j)) for m in range(32))
                      for p in PRIVATE_PERMS)


@lru_cache(None)
def minimal_private_graph(mask):
    choices = []
    for k, p in enumerate(PRIVATE_PERMS):
        moved = sum(1 << FIVE_EDGES.index(tuple(sorted((p[a], p[b]))))
                    for j, (a, b) in enumerate(FIVE_EDGES) if mask & (1 << j))
        choices.append((moved, k))
    smallest = min(choices)[0]
    return smallest, tuple(k for val, k in choices if val == smallest)


@lru_cache(None)
def minimal_private_site(row):
    first, choices = minimal_private_graph(row[0])
    contacts = min(tuple(PRIVATE_MASKS[k][s] for s in row[1:]) for k in choices)
    return (first, *contacts)


def canonical_pair(rows):
    orientations = []
    for p in TIP_PERMS:
        pair = [minimal_private_site((r[0], *(r[j+1] for j in p))) for r in rows]
        orientations.append(tuple(sorted(pair)))
    return min(orientations)


def literal(edges, packing, covering):
    selected = set(map(tuple, covering))
    require(len(selected) == len(covering) and selected <= edges, 'invalid selected edge set')
    used = set()
    for t in packing:
        require(len(t) == 3 and len(set(t)) == 3, 'invalid triangle order')
        triangle = boundary(t)
        require(triangle <= edges and used.isdisjoint(triangle), 'nonedge or repeated packing edge')
        used.update(triangle)
    require(len(selected) <= 2*len(packing), 'cover exceeds packing credit')
    marks = used - selected
    require(marks and all(a < 2 for a, b in marks), 'unsaturated mark outside the two centers')
    # Every triangle lost by deleting a marked spoke is among the triangles at
    # its center. The two supplied links give these triangles in the ambient graph.
    for c in (0, 1):
        for a, b in combinations(sorted(neighbors(edges, c)), 2):
            if (a, b) in edges:
                require(selected.intersection(boundary((a, b, c))), 'uncovered centered triangle')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--catalogue', type=Path, help='verify exact selection and row indices against the full survivor catalogue')
    args = parser.parse_args()
    records = [json.loads(s) for s in (HERE/'witnesses.jsonl').read_text().splitlines()]
    pending = json.loads((HERE/'unresolved.json').read_text())
    require(tuple(i for i, r in pending) == ELSEWHERE, 'wrong list of unresolved indices')
    keys = {}
    seen = set()
    incidence = Counter()
    for i, rows, *data in records + pending:
        pair = tuple(map(tuple, rows))
        require(i not in keys and pair not in seen and canonical_pair(pair) == pair, 'duplicate or noncanonical original row')
        site_spokes = [t for row in pair for t in tight_spokes_at_site(row)]
        require(site_spokes, 'no tight spoke in either complete link')
        edges = graph(pair)
        geometry = count_geometry(edges)
        require(geometry == (sum(t<=5 for t in site_spokes),sum(t>5 for t in site_spokes)),
                'the one-site and two-center edge scans disagree')
        keys[i] = rows
        seen.add(pair)
        incidence[geometry] += 1
        if data:
            require(len(data) == 2, 'expected a packing and cover')
            literal(edges, *data)
    require(len(records) == 704 and len(pending) == 8 and incidence == {(1,0):701,(2,0):4,(1,1):4,(0,1):3}, 'unexpected coverage')
    if args.catalogue:
        source = json.loads(args.catalogue.read_text())
        require(len(source) == 100119, 'unexpected upstream catalogue size')
        selected = {i for i, rows in enumerate(source) if any(tight_spokes_at_site(tuple(r)) for r in rows)}
        require(selected == set(keys), 'embedded keys do not exhaust the selected catalogue rows')
        require(all(keys[i] == source[i] for i in selected), 'embedded row differs from original orientation')
    print('712 canonical K2,3 pairs with another tight edge at an original center; 704 with one incidence, 8 with two')
    print('704 literal packing and cover certificates pass; 8 pairs require a separate argument')


if __name__ == '__main__':
    main()
