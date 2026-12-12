"""Replay the orientation and three-star tests for the eight exceptional records."""
from collections import defaultdict
from itertools import combinations, permutations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
TRIPLE = {2, 3, 4}


def edge(x, y):
    return tuple(sorted((x, y)))


def boundary(vertices):
    return set(combinations(sorted(vertices), 2))


def neighbors(edges, vertex):
    return {b if a == vertex else a for a, b in edges if vertex in (a, b)}


def induced(edges, vertices):
    return edges & boundary(vertices)


def forced_graph(rows):
    edges = boundary(range(7)) - boundary(TRIPLE) - {(5, 6)}
    for c, (private, *contacts) in enumerate(rows):
        start = 7 + 5 * c
        for bit, (i, j) in enumerate(combinations(range(5), 2)):
            if private >> bit & 1:
                edges.update([edge(start + i, start + j), (c, start + i), (c, start + j)])
        for tip, parents in enumerate(contacts, 2):
            for i in range(5):
                if parents >> i & 1:
                    edges.update([(tip, start + i), (c, start + i)])
    return edges


def orders(edges, center, peer, other):
    link = neighbors(edges, center)
    common = link & neighbors(edges, peer)
    if len(common) != 5 or not TRIPLE | {other} <= common:
        raise ValueError('incorrect rooted six-four-clique neighborhood')
    spare, = common - TRIPLE - {other}
    private = link - common - {peer}
    for b, p in product(permutations(sorted(TRIPLE)), permutations(sorted(private))):
        yield (peer, other, *b, spare, *p)


def signature(edges, center, peer, other):
    size = len(neighbors(edges, center))
    positions = list(combinations(range(size), 2))
    def code(order):
        return sum(1 << bit for bit, (i, j) in enumerate(positions)
                   if edge(order[i], order[j]) in edges)
    return size, min(code(order) for order in orders(edges, center, peer, other))


def incidence(edges):
    found = []
    for c in (0, 1):
        for a in neighbors(edges, c) - {1 - c}:
            common = neighbors(edges, c) & neighbors(edges, a)
            if len(induced(edges, common)) == 6:
                found.append((c, 1 - c, a))
    if len(found) != 1:
        raise ValueError('expected a unique second tight spoke in each exceptional pair')
    return found[0]


def self_overlaps(edges, c, x, y):
    center_link = neighbors(edges, c)
    link_edges = induced(edges, center_link)
    source = next(orders(edges, c, x, y))
    # The second and third known centers have five common neighbors. Their
    # three common tips, original center and additional private vertex match.
    overlap = neighbors(edges, x) & neighbors(edges, y)
    if len(overlap) != 5 or not TRIPLE | {c} <= overlap:
        raise ValueError('unexpected two-center intersection')
    shared, = overlap - TRIPLE - {c}
    vertices = set().union(*edges)
    for order in orders(edges, c, y, x):
        mapping = dict(zip(source, order))
        mapping.update({c: c, shared: shared})
        if {edge(mapping[a], mapping[b]) for a, b in link_edges} != link_edges:
            continue
        fresh = sorted(vertices - mapping.keys())
        mapping.update({a: 20 + i for i, a in enumerate(fresh)})
        second = {edge(mapping[a], mapping[b]) for a, b in edges}
        combined = edges | second
        def preserved(part, center):
            link = neighbors(part, center)
            return neighbors(combined, center) == link and induced(combined, link) == induced(part, link)
        if preserved(edges, c) and preserved(edges, x) and preserved(second, c) and preserved(second, y):
            yield tuple(sorted(combined))


def verify_packing(edges, centers, row):
    selected = set(map(tuple, row['selected']))
    packing = row['packing']
    if len(selected) != len(row['selected']) or not selected <= edges or len(selected) > 2 * len(packing):
        raise ValueError('invalid selection')
    used = set()
    for triangle in packing:
        rims = boundary(triangle)
        if len(rims) != 3 or len(set(triangle)) != 3 or not rims <= edges or used & rims:
            raise ValueError('invalid triangle packing')
        used.update(rims)
    marks = used - selected
    if not marks:
        raise ValueError('packing has no marks')
    for a, b in marks:
        common = neighbors(edges, a) & neighbors(edges, b)
        if not centers & {a, b} and len(common) != 5:
            raise ValueError('an unexposed mark is missing a saturation certificate')
        if any(not selected & boundary((a, b, p)) for p in common):
            raise ValueError('uncovered triangle on a mark')


def replay():
    data = HERE / 'certificates'
    graphs = {i: forced_graph(pair) for i, pair in json.loads((HERE / 'two-center' / 'unresolved.json').read_text())}
    incidences = {i: incidence(g) for i, g in graphs.items()}
    role = defaultdict(set)
    for i, (c, x, a) in incidences.items():
        role[signature(graphs[i], c, x, a)].add(i)
    reversible = {}
    for i, (c, x, a) in incidences.items():
        possibilities = role[signature(graphs[i], c, a, x)]
        if possibilities:
            if possibilities != {i}:
                raise ValueError('rerooted row has a different partner')
            if a not in (5, 6):
                raise ValueError('remaining case has a private reroot')
            reversible[i] = set(self_overlaps(graphs[i], c, x, a))
    if len(graphs) != 8 or {i: len(v) for i, v in reversible.items()} != {413: 3, 26625: 1}:
        raise ValueError('unexpected rooted or amalgamated domain')
    certs = json.loads((data / 'glued.json').read_text())
    for row in certs:
        i = row['index']
        key = tuple(map(tuple, row['edges']))
        if key not in reversible[i]:
            raise ValueError('duplicate or unknown amalgam')
        verify_packing(set(key), set(incidences[i]), row)
        reversible[i].remove(key)
        print(f"case {i}: {len(row['packing'])} packed, {len(row['selected'])} selected")
    if any(reversible.values()):
        raise ValueError('uncovered amalgam')


if __name__ == '__main__':
    replay()
