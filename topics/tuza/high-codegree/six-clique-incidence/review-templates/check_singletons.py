"""Expand positive singleton hints from their exact graph definitions."""
from collections import Counter
from itertools import combinations

PAIRS = list(combinations(range(6), 2))


def link_graph(signature, site):
    outer = {edge for bit, edge in enumerate(PAIRS) if site >> bit & 1}
    active = [v for v in range(6) if v < len(signature) or any(v in e for e in outer)]
    label = {v: 5+i for i, v in enumerate(active)}
    edges = set(combinations(range(5), 2))
    cursor = 0
    for v, weight in enumerate(signature):
        edges |= {(j, label[v]) for j in range(cursor, cursor+weight)}
        cursor += weight
    assert cursor <= 5
    edges |= {tuple(sorted((label[a], label[b]))) for a, b in outer}
    return 5+len(active), sorted(edges)


def verify(hints, certificate_text):
    records = certificate_text.splitlines()
    assert len(records) == len(hints["hints"])
    histogram = Counter()
    for expected, (suggestion, line) in enumerate(zip(hints["hints"], records)):
        sig, site = suggestion
        signature = hints["signatures"][sig]
        n, edges = link_graph(signature, site)
        fields = list(map(int, line.split()))
        row, qmask, mmask, count = fields[:4]
        assert row == expected and len(fields) == 4+count
        assert 0 <= qmask < 1 << n and 0 <= mmask < 1 << len(edges)
        Q = {v for v in range(n) if qmask >> v & 1}
        M = {edge for bit, edge in enumerate(edges) if mmask >> bit & 1}
        endpoints = [v for edge in M for v in edge]
        assert len(endpoints) == len(set(endpoints))
        T = [(code & 15, code >> 4 & 15, code >> 8 & 15) for code in fields[4:]]
        apex = n
        graph = set(edges) | {(v, apex) for v in range(n)}
        packing = T + [(a, b, apex) for a, b in M]
        spent = set()
        for triangle in packing:
            assert len(set(triangle)) == 3
            boundary = set(combinations(sorted(triangle), 2))
            assert boundary <= graph and not spent & boundary
            spent |= boundary
        cover = {edge for triangle in T for edge in combinations(sorted(triangle), 2)}
        cover |= M | {(v, apex) for v in Q}
        assert cover <= graph and len(cover) <= 2 * len(packing)
        assert {e for e in spent if apex not in e} <= cover
        assert all({(a, b), (a, apex), (b, apex)} & cover for a, b in edges)
        histogram[count] += 1
    return dict(positive_certificates=len(records), triangle_count_histogram=dict(sorted(histogram.items())))
