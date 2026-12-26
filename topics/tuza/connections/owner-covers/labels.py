"""Odd contact labels in one pageless packing. Python 3.10 or later."""

from collections import Counter
from itertools import combinations


def edge(a, b):
    assert a != b
    return tuple(sorted((a, b)))


def triangle(a, b, c):
    return frozenset([edge(a, b), edge(a, c), edge(b, c)])


def neighbors(edges):
    answer = {}
    for a, b in edges:
        answer.setdefault(a, set()).add(b)
        answer.setdefault(b, set()).add(a)
    return answer


def triangles(edges):
    adj = neighbors(edges)
    return {triangle(a, b, c) for a, b in edges for c in adj[a] & adj[b] if b < c}


def distance(edges, root, end):
    adj = neighbors(edges)
    layer, reached = {root}, set()
    for d in range(len(adj)):
        if end in layer:
            return d
        reached |= layer
        layer = {v for u in layer for v in adj[u]} - reached
    raise AssertionError("disconnected")


def check():
    n = 50
    bases = {(i, n + ((i + a) % n)) for i in range(n) for a in (0, 1, 3)}
    adj = neighbors(bases)
    assert all(len(y) == 3 for y in adj.values())
    assert all(len(adj[a] & adj[b]) < 2 for a, b in combinations(adj, 2))
    old_packed = set()
    graph = set(bases)
    for i, (p, q) in enumerate(sorted(bases)):
        old_packed.update(triangle(p, q, 2 * n + i))
        graph.update(edge(2 * n + i, x) for x in {p, q} | adj[p] | adj[q])
    first, second = 2 * n, n // 2
    old_distance = distance(graph, first, second)
    assert old_distance >= 4
    odd_length = distance(graph - old_packed, first, second)
    assert odd_length % 2 == 1

    def identify(edges):
        return {edge(second if u == first else u, second if v == first else v) for u, v in edges}

    new_graph, packed = identify(graph), identify(old_packed)
    assert len(new_graph) == len(graph)
    assert len(packed) == 3 * len(bases)
    faces = triangles(new_graph)
    assert faces == {frozenset(identify(f)) for f in triangles(graph)}
    labels, targets, row = Counter(), Counter(), Counter()
    for t in faces:
        b, = t & bases
        if t <= packed:
            continue
        e, = t - packed
        leg, = (t & packed) - bases
        labels[e] += 1
        targets[leg] += 1
        row[b] += 1
    assert set(row.values()) == {4} and len(row) == len(bases)
    assert set(labels.values()) == {1} and set(targets.values()) == {2}
    assert not triangles(set(labels))
    print("identified graph, old distance", old_distance, "odd cycle length", odd_length)
    print("owners", len(row), "triangles", len(faces), "contact labels", len(labels))
    print("row size", min(row.values()), "target load", max(targets.values()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check()
