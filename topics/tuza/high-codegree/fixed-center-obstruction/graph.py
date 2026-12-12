"""Construct both labelled graphs and output the small packing search instance."""

from collections import Counter
from itertools import combinations
import sys


def boundary(vertices):
    return set(combinations(sorted(vertices), 2))


def triangles(edges):
    vertices = {v for edge in edges for v in edge}
    return {t for t in combinations(sorted(vertices), 3) if boundary(t) <= edges}


def multiplicities(ts):
    return Counter(e for t in ts for e in boundary(t))


def eligible(ts):
    return {e for e, count in multiplicities(ts).items() if e[0] in {0, 1} or count == 5}


def graphs():
    # Each row lists the neighbors with larger labels.
    upper = [
        (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11), (2, 3, 4, 5, 6, 12, 13, 14, 15, 16),
        (6, 8, 9, 10, 12, 13, 14), (4, 5, 6, 8), (5, 6, 9), (10, 11, 12, 16),
        (7, 16), (8, 9, 10, 11), (10, 11), (10, 11), (), (),
        (14, 15, 16), (14, 15, 16), (15,), (), (),
    ]
    h = {(i, j) for i, row in enumerate(upper) for j in row}
    g = set(h)
    groups = [(5, 10, 11), (3, 8), (4, 9), (6, 7), (6, 16), (13, 16)]
    for i, group in enumerate(groups):
        u = 17 + 2 * i
        g.add((u, u + 1))
        g.update((v, w) for v in group for w in (u, u + 1))
    return h, g


def verify():
    h, g = graphs()
    th, tg = triangles(h), triangles(g)
    assert (len(h), len(th), len(g), len(tg)) == (56, 59, 88, 86)
    assert h == {e for e in g if e[1] < 17}
    assert eligible(th) == eligible(tg) <= h
    assert {e for e in g if e[0] < 2} == {e for e in h if e[0] < 2}
    assert boundary(range(7)) - g == {(2, 3), (2, 4), (2, 5), (5, 6)}
    adj = [set() for _ in range(29)]
    for a, b in g:
        adj[a].add(b)
        adj[b].add(a)
    assert max(map(len, adj)) == 11
    assert all(2 <= len(adj[a] & adj[b]) <= 5 for a, b in g)
    for a, b in g:
        common = adj[a] & adj[b]
        if len(common) == 5:
            assert len(boundary(common) & g) <= 6
    assert all(len(adj[a] & adj[b] & adj[c]) < 4 for a, b, c in tg)

    # A reduction when marks at the private vertices 19 and 20 are allowed.
    marked = boundary([3, 8, 19, 20]) - {(3, 8)}
    selected = {(3, 8), (19, 20)}
    packed = (3, 19, 20)
    assert marked <= g and selected <= g and packed in tg
    assert boundary(packed) <= marked | selected and len(selected) == 2
    assert all(boundary(t) & selected for t in tg if boundary(t) & marked)

    # Give explicit bounds on Tuza's two invariants for this particular graph.
    unhit = set(tg)
    cover = set()
    while unhit:
        frequency = multiplicities(unhit)
        edge = min(frequency, key=lambda e: (-frequency[e], e))
        cover.add(edge)
        unhit = {t for t in unhit if edge not in boundary(t)}
    spent = set()
    packing = []
    for t in sorted(tg):
        if spent.isdisjoint(boundary(t)):
            packing.append(t)
            spent.update(boundary(t))
    assert len(cover) == 31 and all(boundary(t) & cover for t in tg)
    assert len(packing) == 20 and len(spent) == 3 * len(packing)
    assert len(eligible(th)) == 21
    assert Counter(multiplicities(tg).values()) == {2: 41, 3: 26, 4: 7, 5: 14}

    if sys.argv[1:] == ["--instance"]:
        index = {e: i for i, e in enumerate(sorted(h))}
        def bits(edge_set):
            return sum(1 << index[e] for e in edge_set)
        print(len(h), len(th), bits(eligible(th)))
        for t in sorted(th):
            print(bits(boundary(t)))
    else:
        assert not sys.argv[1:]
        print("H: 17 vertices, 56 edges, 59 triangles")
        print("G: 29 vertices, 88 edges, 86 triangles")
        print("Eligibility is unchanged, both structural filters pass, and the private reduction passes.")


if __name__ == "__main__":
    verify()
