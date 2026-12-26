"""Exhaustive checks for the small separating graphs in peeling.md. Python 3.9+."""
from functools import lru_cache
from itertools import combinations


def induced(vertices, edges):
    return frozenset((x, y) for x, y in edges if x in vertices and y in vertices)


def link(x, edges, omit=None):
    neighbors = {v for e in edges if x in e for v in e if v not in (x, omit)}
    return induced(neighbors, edges)


def bipartite(edges):
    color = {}
    graph = {}
    for x, y in edges:
        graph.setdefault(x, set()).add(y)
        graph.setdefault(y, set()).add(x)
    for x in graph:
        if x in color:
            continue
        color[x] = 0
        stack = [x]
        while stack:
            u = stack.pop()
            for v in graph[u]:
                if v not in color:
                    color[v] = 1 - color[u]
                    stack.append(v)
                elif color[v] == color[u]:
                    return False
    return True


def triangles(vertices, edges):
    return [set(t) for t in combinations(sorted(vertices), 3)
            if all(e in edges for e in combinations(t, 2))]


def all_marked(vertices, edges):
    marked = {x for x in vertices if not bipartite(link(x, edges))}
    triples = triangles(vertices, edges)
    while True:
        more = set().union(*(t for t in triples if len(t & marked) >= 2))
        if more <= marked:
            return marked == vertices
        marked.update(more)


def endpoint_test(edges):
    """Count all nonempty matchings. Find the minimum cover size by branching."""
    pairs = sorted(edges)

    @lru_cache(maxsize=None)
    def cover_cost(F):
        if not F:
            return 0
        return 1 + min(cover_cost(tuple(e for e in F if v not in e)) for v in F[0])

    def visit(i, taken, matching):
        count = 0
        if matching:
            lost = tuple(e for e in pairs if taken.intersection(e) and e not in matching)
            if cover_cost(lost) <= len(matching):
                raise ValueError(("endpoint test failed", matching, lost))
            count += 1
        for j in range(i, len(pairs)):
            e = pairs[j]
            if not taken.intersection(e):
                count += visit(j + 1, taken.union(e), matching + [e])
        return count

    return visit(0, set(), [])


def check(m, r):
    W = set(range(2*m))
    A = set(range(2*m, 2*m+r))
    B = set(range(2*m+r, 2*m+2*r))
    vertices = W | A | B
    edges = {(x, x+1) for x in range(0, 2*m, 2)}
    for U, V in [(W, A), (W, B), (A, B)]:
        edges.update((x, y) for x in U for y in V)
    for z in [None] + sorted(vertices):
        active = vertices - {z}
        if not all_marked(active, induced(active, edges)):
            raise ValueError(("group available", z))
    # Permutations of pairs, swaps within each pair and permutations and
    # exchange of the two independent classes give exactly two vertex orbits.
    counts = [endpoint_test(link(x, edges)) for x in (0, 2*m)]
    triples = triangles(vertices, edges)
    total = len(triples)
    reached = [triples.pop()]
    for t in reached:
        for u in triples.copy():
            if len(t & u) == 2:
                triples.remove(u)
                reached.append(u)
    if triples:
        raise ValueError("more than one triangle component")
    steps = 0
    while edges:
        for x, z in sorted(edges, reverse=True):
            if bipartite(link(x, edges, z) | link(z, edges, x)):
                edges.remove((x, z))
                steps += 1
                break
        else:
            raise ValueError("edge test stuck")
    print(f"m={m}, r={r}, triangles={total}, W and A matchings={counts}, deletions={steps}")


if __name__ == "__main__":
    for params in [(2, 3), (3, 4), (3, 5)]:
        check(*params)
