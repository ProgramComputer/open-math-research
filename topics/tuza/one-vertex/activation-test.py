"""Verify the local matching obstruction in Section 5 of activation.md."""

from itertools import product


def make_graph(m):
    sizes = {'x': 1, 'y': 1, 'z': 1}
    edges = [('u', 'v')]
    for a in ('u', 'v'):
        sizes[a] = 2
        sizes[a + 'p'] = m - 1
        sizes[a + 'l'] = sizes[a + 'r'] = m
        edges.extend([('x', a + 'l'), ('y', a + 'r'), (a + 'l', a + 'r')])
        for group in (a, a + 'p'):
            for b in ('x', 'y', a + 'l', a + 'r'):
                edges.append((group, b))
    edges.extend(('z', a) for a in sizes if a != 'z')
    neighbors = {u: set() for u in sizes}
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    return sizes, neighbors


def check(sizes, neighbors, center):
    labels = sorted(neighbors[center])
    counts = [sizes[u] for u in labels]
    n = sum(counts)
    adj = [[labels.index(v) for v in neighbors[u] if v in labels]
           for u in labels]
    assert min(sum(counts[j] for j in row) for row in adj) >= 2
    tests = 0
    for s in product(*(range(k + 1) for k in counts)):
        c = n - sum(s)
        if not c:
            continue
        degree = [sum(s[j] for j in row) for row in adj]
        eligible = 0
        for size, d, row in zip(s, degree, adj):
            if d == 0 or (d == 1 and all(s[j] == 0 or degree[j] == 1 for j in row)):
                eligible += size
        assert eligible < c, (center, labels, s, eligible, c)
        tests += 1
    return tests


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    sizes, neighbors = make_graph(4)
    total = sum(check(sizes, neighbors, center) for center in sizes)
    print('vertices', sum(sizes.values()), 'link classes', len(sizes),
          'nonempty cover profiles', total)
