"""Check the glued example of asymmetric.md using only standard Python."""
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

make_graph = run_path(Path(__file__).with_name('activation-test.py'))['make_graph']


def glued(m):
    sizes, links = make_graph(m)
    shared = {'u', 'z'}
    for label in ('vp', 'vl', 'vr'):
        key = label + '0'
        shared.add(key)
        sizes[key] = 1
        sizes[label] -= 1
        links[key] = links[label].copy()
        for neighbor in links[key]:
            links[neighbor].add(key)

    def side(k):
        return 0 if k in shared else 1

    vertices = {}
    for label, n in sizes.items():
        for copy in range(side(label)+1):
            for i in range(n):
                vertices[label, copy, i] = set()
    for a, b in combinations(vertices, 2):
        if b[0] in links[a[0]] and (a[0] in shared or b[0] in shared or a[1] == b[1]):
            vertices[a].add(b)
            vertices[b].add(a)
    return sizes, links, shared, vertices


def bipartite(graph, selected):
    bits = {}
    for root in selected:
        if root in bits:
            continue
        bits[root] = 0
        queue = [root]
        while queue:
            u = queue.pop()
            for v in graph[u] & selected:
                if v in bits:
                    if bits[u] == bits[v]:
                        return False
                else:
                    bits[v] = 1 - bits[u]
                    queue.append(v)
    return True


def initial_marks(graph, vertices):
    return {v for v in vertices if not bipartite(graph, graph[v] & vertices)}


def mark(graph, vertices):
    marked = initial_marks(graph, vertices)
    while True:
        added = set()
        for u in vertices - marked:
            ends = graph[u] & marked
            if any(ends & graph[v] for v in ends):
                added.add(u)
        if not added:
            return marked
        marked |= added


def check_deletions(graph):
    z = ('z', 0, 0)
    vertices = set(graph)
    base = vertices - {z}
    marks = initial_marks(graph, base)
    assert marks == {v for v in base if v[0] in {'u', 'v'}}
    bad = 0
    for a, b in combinations(marks, 2):
        if b not in graph[a]:
            continue
        common = graph[a] & graph[b] & base
        assert len(common) == 2 and {v[0] for v in common} == {'x', 'y'}
        for x in common:
            assert sum(bipartite(graph, graph[u] & (base - {x})) for u in (a, b)) == 1
        bad += 1
    assert bad == 8
    pairs = 0
    for q in vertices:
        rest = vertices - {q}
        assert mark(graph, rest) == rest
        inactive = initial_marks(graph, rest)
        if q != z:
            assert inactive == rest
        for x in rest - inactive:
            assert mark(graph, rest - {x}) == rest - {x}
            pairs += 1
    print('vertices', len(graph), 'bad edges', bad, 'two-deletion tests', pairs)


def check_shared_link(sizes, links, shared, center):
    labels = sorted(links[center])
    counts = [sizes[g] for g in labels]
    weights = [1 if g in shared else 2 for g in labels]
    n = sum(t*q for t,q in zip(weights,counts))
    adj = [[labels.index(v) for v in links[u] if v in labels] for u in labels]
    assert min(sum(counts[j] for j in row) for row in adj) >= 2
    tested = 0
    for s in product(*(range(k+1) for k in counts)):
        c = n - sum(t*q for t,q in zip(weights,s))
        if not c:
            continue
        degree = [sum(s[j] for j in row) for row in adj]
        eligible = 0
        for i, (size, d, row) in enumerate(zip(s, degree, adj)):
            if d == 0 or (d == 1 and all(s[j] == 0 or degree[j] == 1 for j in row)):
                eligible += weights[i] * size
        assert eligible < c, (labels, s, eligible, c)
        tested += 1
    return tested


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    sizes, links, shared, graph = glued(4)
    check_deletions(graph)
    total = sum(check_shared_link(sizes, links, shared, v) for v in sorted(shared))
    print('shared center classes', len(shared), 'nonempty weighted cover profiles', total)
