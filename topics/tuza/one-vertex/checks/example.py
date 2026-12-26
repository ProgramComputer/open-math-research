"""Direct check of the four-cycle example, independent of external graph libraries."""

from itertools import combinations, product


def skeleton():
    h = {(letter, i): set() for letter in "uab" for i in range(4)}
    for i in range(4):
        u, a, b = [(letter, i) for letter in "uab"]
        prev, nxt = ("u", (i - 1) % 4), ("u", (i + 1) % 4)
        for v, w in ((u, nxt), (a, b), (u, a), (u, b), (prev, a), (nxt, b)):
            h[v].add(w)
            h[w].add(v)
    return h


def example(h, m):
    v = [(letter, i, j) for letter, i in h for j in range(m)] + ["x", "z"]
    adj = {a: set() for a in v}
    for a, b in combinations(v, 2):
        if b == "z" or (b == "x" and a[0] == "u") or (b != "x" and b[:2] in h[a[:2]]):
            adj[a].add(b)
            adj[b].add(a)
    return adj


def bipartite(adj, link):
    unseen = set(link)
    color = {}
    while unseen:
        start = unseen.pop()
        color[start] = 0
        stack = [start]
        while stack:
            a = stack.pop()
            for b in adj[a] & link:
                if b in color:
                    if color[b] == color[a]:
                        return False
                else:
                    unseen.remove(b)
                    color[b] = 1 - color[a]
                    stack.append(b)
    return True


def check_path(adj, v, seq):
    assert adj[v] == set(seq)
    for pos, w in enumerate(seq):
        assert adj[w] & adj[v] == set(seq[max(0, pos - 1):pos] + seq[pos + 1:pos + 2])


def check(m):
    h = skeleton()
    for i in range(4):
        prev, nxt = (i - 1) % 4, (i + 1) % 4
        check_path(h, ("u", i), [("b", prev), ("u", prev), ("a", i), ("b", i), ("u", nxt), ("a", nxt)])
        check_path(h, ("a", i), [("b", i), ("u", i), ("u", prev)])
        check_path(h, ("b", i), [("a", i), ("u", i), ("u", nxt)])

    adj = example(h, m)
    vertices = set(adj)
    base = vertices - {"x", "z"}
    edges = sum(map(len, adj.values())) // 2
    triangles = [set(t) for t in combinations(adj, 3) if all(a in adj[b] for a, b in combinations(t, 2))]
    assert len(vertices) == 12*m + 2 and edges == 24*m*m + 16*m + 1
    assert len(triangles) == 12*m**3 + 28*m*m + 4*m
    assert all(bipartite(adj, adj[v] & base) for v in base)
    assert bipartite(adj, adj["x"] - {"z"})
    for i, j in product(range(4), range(m)):
        rim = ["x", ("u", (i-1) % 4, 0), ("a", i, 0), ("b", i, 0), ("u", (i+1) % 4, 0)]
        assert set(rim) <= adj["u", i, j]
        assert all(w in adj[v] for v, w in zip(rim, rim[1:] + rim[:1]))

    for exception in list(adj) + [None]:
        remaining = vertices - {exception}
        marked = {v for v in remaining if not bipartite(adj, adj[v] & remaining)}
        if exception == "z":
            assert marked == {v for v in base if v[0] == "u"}
            # Apply just one synchronous round of the marking rule.
            forced = set().union(*(t for t in triangles if t <= remaining and len(t & marked) == 2))
            assert marked | forced == remaining
        else:
            assert marked == remaining
            outside_z = remaining - {"z"}
            assert set().union(*(t for t in triangles if t <= outside_z)) == outside_z

    palette = {v: (v[1] % 2 if v[0] == "u" else 2 if v[0] == "a" else 3) for v in base}
    palette.update({"x": 2, "z": 4})
    assert all(palette[a] != palette[b] for a in vertices for b in adj[a])
    print(f"m={m} vertices={len(vertices)} edges={edges} triangles={len(triangles)} "
          f"old criterion fails to start in all {len(vertices)+1} choices")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    for m in range(2, 7):
        check(m)
