"""Check the two local book-five reductions at a pentagonal rim."""
from itertools import combinations, product
from pathlib import Path
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def edge(a, b):
    return tuple(sorted((a, b)))


def triangle_edges(vertices):
    return set(combinations(sorted(vertices), 2))


def reconstruct(state):
    rim = ((1, 2), (2, 3), (3, 4), (4, 5), (1, 5))
    edges = set(rim) | {(0, v) for v in range(1, 6)}
    for pair, page in zip(rim, state):
        if page is not None:
            edges.update(edge(v, page) for v in pair)
    rim_region = set().union(*edges)
    edges.update(edge(b, v) for b in (20, 21, 22) for v in rim_region)
    return edges


def check(key, state, record):
    edges = reconstruct(state)
    vertices = set().union(*edges)
    triangles = [triangle_edges(t) for t in combinations(vertices, 3) if triangle_edges(t) <= edges]
    selected = set(map(tuple, record['cover']))
    packing = [tuple(t) for t in record['packing']]
    used = set()
    for t in packing:
        require(len(t) == 3 and len(set(t)) == 3, 'invalid triangle')
        es = triangle_edges(t)
        require(es <= edges and es.isdisjoint(used), 'packing edge or overlap failure')
        used.update(es)
    marks = used - selected
    require(marks and selected <= edges and len(selected) <= 2 * len(packing), 'budget or edge failure')
    for m in marks:
        pages = [t for t in triangles if m in t]
        require(len(pages) == 5 and all(t & selected for t in pages), 'unhit or unsaturated mark')
    print(f'{key}: {len(packing)} packed, {len(selected)} selected, {len(marks)} saturated marks')


def main():
    records = json.loads(Path(__file__).with_name('certificates.json').read_text())
    kinds = {'distinct_adjacent': (None, None, None, 6, 7),
             'constant_three': (None, None, 6, 6, 6)}
    require(records.keys() == kinds.keys(), 'wrong certificate types')
    for key, state in kinds.items():
        check(key, state, records[key])

    # Every run of three is constant or has two unequal adjacent labels.
    for a, b, c in product(range(3), repeat=3):
        require(a == b == c or a != b or b != c, 'unclassified page run')
    # Four marked edges on a pentagon contain a marked run of length three.
    for state in product((False, True), repeat=5):
        if sum(state) >= 4:
            cyclic = state + state
            require(any(all(cyclic[i:i+3]) for i in range(5)), 'unclassified rim pattern')


if __name__ == '__main__':
    main()
