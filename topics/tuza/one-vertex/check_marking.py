"""Check the separating example and compare the marking rule with subset search."""
from itertools import combinations


def induced(graph, vertices):
    return {x: graph[x] & vertices for x in vertices}


def bipartite(graph, vertices):
    color = {}
    for root in vertices:
        if root in color:
            continue
        color[root] = 0
        stack = [root]
        while stack:
            x = stack.pop()
            for y in graph[x] & vertices:
                if y in color:
                    if color[y] == color[x]:
                        return False
                else:
                    color[y] = 1 - color[x]
                    stack.append(y)
    return True


def group(graph):
    marked = {x for x in graph if not bipartite(graph, graph[x])}
    queue = list(marked)
    while queue:
        x = queue.pop()
        for y in graph[x] & marked:
            for z in (graph[x] & graph[y]) - marked:
                marked.add(z)
                queue.append(z)
    return set(graph) - marked


def oracle(g):
    # Independent test for at most five vertices. No link can have an
    # odd cycle other than a triangle on at most four vertices.
    assert len(g) <= 5
    def clique(vs):
        return all(y in g[x] for x, y in combinations(vs, 2))
    bad = {x for q in combinations(g, 4) if clique(q) for x in q}
    triangles = [set(q) for q in combinations(g, 3) if clique(q)]
    union = set()
    for k in range(1, len(g) + 1):
        for a in combinations(set(g) - bad, k):
            if all(len(q.intersection(a)) != 1 for q in triangles):
                union.update(a)
    return union


def add(g, x, y):
    g[x].add(y)
    g[y].add(x)


def wheels(m):
    centers = set(range(3 * m))
    rim = set(range(3 * m, 18 * m))
    apex = 18 * m
    g = {i: set() for i in range(apex + 1)}
    def join(i, j):
        for a in range(m):
            for b in range(m):
                add(g, i * m + a, j * m + b)
    for i in range(3):
        join(i, (i + 1) % 3)
        k = 3 + 5 * i
        for j in range(5):
            join(i, k + j)
            join(k + j, k + (j + 1) % 5)
    for i in centers | rim:
        add(g, i, apex)
    return g, centers, rim, apex


def hub_triangle(h):
    bad = {x for x in h if not bipartite(h, h[x])}
    return any(h[x] & h[y] & bad for x in bad for y in h[x] & bad)


def test():
    edges = list(combinations(range(5), 2))
    for mask in range(1 << len(edges)):
        g = {i: set() for i in range(5)}
        for k, (x, y) in enumerate(edges):
            if mask >> k & 1:
                add(g, x, y)
        assert group(g) == oracle(g)
    print("PASS all 1024 labeled graphs on five vertices")
    for m in (2, 3, 5, 10):
        g, centers, rim, z = wheels(m)
        assert group(induced(g, centers | rim)) == rim
        assert group(induced(g, centers)) == centers
        assert all(hub_triangle(induced(g, set(g) - {x})) for x in g)
        assert min(len(g[x] & g[y]) for x in g for y in g[x]) >= m
        print("PASS", m, "copies,", len(g), "choices of deleted vertex")


if __name__ == "__main__":
    test()
