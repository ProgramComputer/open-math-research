"""Directly replay the literal under each labeled completion in its orbit."""
from itertools import combinations, permutations, product
import json
import sys
from pathlib import Path


def edge(i, j):
    return frozenset((i, j))


parts = ((3, 4, 5), (6, 7, 8), (9, 10))
optional = [edge(i, j) for i, j in combinations(range(3, 11), 2)
            if not any(i in part and j in part for part in parts)]
assert len(optional) == 21


def decode(typ, code):
    graph = {edge(i, j) for i, j in combinations(range(3), 2)}
    for i, part in enumerate(parts):
        graph.update(edge(i, j) for j in part)
        graph.update(edge(j, k) for j, k in list(combinations(part, 2))[:typ[i]])
    graph.update(e for j, e in enumerate(optional) if code & 1 << j)
    return graph


def permutations_for(typ):
    baseline = decode(typ, 0)
    for dest in ((0, 1, 2), (1, 0, 2)):
        for blocks in product(*(permutations(parts[i]) for i in dest)):
            p = (*dest, *blocks[0], *blocks[1], *blocks[2], 11, 12, 13)
            if {frozenset(p[i] for i in e) for e in baseline} == baseline:
                yield p


def check_literal(row):
    typ, code = tuple(row['types']), row['cross']
    base = decode(typ, code)
    known = {edge(v, a) for a in (11, 12) for v in range(11)}
    outside = {edge(v, 13) for v in range(11)}
    seen = set()
    for p in permutations_for(typ):
        target = {frozenset(p[i] for i in e) for e in base}
        word = sum(1 << k for k,e in enumerate(optional) if e in target)
        if word in seen:
            continue
        seen.add(word)
        assert target == decode(typ, word)
        graph = target | known | outside
        selections = {edge(p[u], p[v]) for u, v in row['selection']}
        packed = []
        for t in row['packing']:
            packed.extend(edge(p[i], p[j]) for i, j in combinations(t, 2))
        assert len(packed) == len(set(packed)) == 36 and len(selections) == 24
        assert set(packed) | selections <= graph
        # Vertex 13 models all potential exterior third vertices simultaneously.
        for vertices in combinations(range(14), 3):
            sides = {edge(i, j) for i, j in combinations(vertices, 2)}
            if sides <= graph and sides.intersection(packed):
                assert sides & selections
    print(typ, min(seen), len(seen))
    return len(seen)


def original_pair():
    codes = (33342256, 57658419, 57658419)
    edges = {edge(i, j) for i, j in combinations(range(3), 2)}
    edges |= {edge(i, j) for i, j in product(range(3), range(3, 7))}
    for i, c in enumerate(codes):
        part = range(7+i*5, 12+i*5)
        for j, v in enumerate(part):
            edges.add(edge(v, i))
            edges.update(edge(v, tip+3) for tip in range(4) if (c >> (4*j+tip)) & 1)
        edges.update(edge(u, v) for k, (u, v) in enumerate(combinations(part, 2))
                     if (c >> (20+k)) & 1)
    def neighbors(v):
        return {w for w in range(22) if edge(w, v) in edges}
    assert all(len(neighbors(c)) == 11 for c in range(7))
    for x, y, target in ((3, 4, 1), (5, 6, 0)):
        assert edge(x, y) not in edges and neighbors(x) == neighbors(y)
        groups = [(neighbors(x)-{0,1,2}) & neighbors(i) for i in range(3)]
        assert len(set.union(*groups)) == sum(map(len, groups)) == 8
        types = sorted((len(part), sum(edge(u, v) in edges for u, v in combinations(part,2))) for part in groups)
        assert types == [(2, target), (3, 0), (3, 0)]
        print('tip pair', (x,y), types)


def normalize_old_survivors(log):
    for k, row in enumerate(log.read_text().splitlines()[:2]):
        typ = (0, 0, k)
        raw, counts = row.split(':')
        assert counts.split()[:3] == list(map(str, typ))
        neighborhoods = [int(v) for v in raw.split()[2:]]
        assert len(neighborhoods) == 11
        graph = {edge(u, v) for u, v in combinations(range(11), 2)
                 if neighborhoods[u] & 1 << v}
        word = sum(1 << j for j, e in enumerate(optional) if e in graph)
        assert graph == decode(typ, word)
        images = []
        for p in permutations_for(typ):
            mapped = {frozenset(p[i] for i in e) for e in graph}
            images.append(sum(1 << j for j, e in enumerate(optional) if e in mapped))
        assert min(images) == 180917
        print('earlier survivor', typ, min(images))


if __name__ == '__main__':
    source = Path(sys.argv[1])
    total = sum(check_literal(json.loads(line)) for line in source.read_text().splitlines())
    assert total == 49
    original_pair()
    if len(sys.argv) > 2:
        normalize_old_survivors(Path(sys.argv[2]))
