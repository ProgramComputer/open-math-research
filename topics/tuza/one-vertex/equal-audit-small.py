"""Independent finite checks for the one-vertex equality proof.

Run with Python 3.10+ without optimization. Label the exceptional vertex 6.
Isolated vertices pad smaller instances. No external packages are required.
"""
from itertools import combinations

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

base = range(6)
z = 6
vertices = range(z + 1)
edges = list(combinations(base, 2)) + [(v, z) for v in base]
edge = [[0 for u in vertices] for v in vertices]
for i, (u, v) in enumerate(edges):
    edge[u][v] = edge[v][u] = 1 << i
base_size = 1 << (len(edges) - z)
total = 1 << len(edges)
spokes = total - base_size
triangles = [
    edge[u][v] | edge[u][w] | edge[v][w]
    for u, v, w in combinations(vertices, 3)
]
contains = {
    1 << i: [t for t in triangles if t & (1 << i)]
    for i in range(len(edges))
}


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask -= b


def local(g):
    for u in base:
        link = [v for v in base if g & edge[u][v]]
        color = {}
        for v in link:
            if v in color:
                continue
            color[v] = False
            stack = [v]
            while stack:
                a = stack.pop()
                for b in link:
                    if not g & edge[a][b]:
                        continue
                    if b not in color:
                        color[b] = not color[a]
                        stack.append(b)
                    elif color[b] == color[a]:
                        return False
    return True


def classified(g):
    # Merge exactly the edge-sharing triangle components.
    components = []
    for t in triangles:
        if g & t == t:
            new = []
            for c in components:
                if c & t:
                    t |= c
                else:
                    new.append(c)
            components = new + [t]
    for c in components:
        if c.bit_count() != 6:
            return False
        if len({v for e in bits(c) for v in edges[e.bit_length() - 1]}) != 4:
            return False
    return True


def values():
    packing, cover = bytearray(total), bytearray(total)
    for g in range(total):
        for t in triangles:
            if t & g != t:
                continue
            # Any cover hits t. A packing either avoids e or uses e once.
            a = t & -t
            b = (t - a) & -(t - a)
            c = t - a - b
            cover[g] = 1 + min(cover[g - a], cover[g - b], cover[g - c])
            best = packing[g - a]
            for s in contains[a]:
                if g & s == s:
                    best = max(best, 1 + packing[g - s])
            packing[g] = best
            break
    return packing, cover


def audit():
    nu, tau = values()
    ok = [local(g) for g in range(base_size)]
    classes = [0] * 4
    tight = nonempty = near = pairs = exchanges = exceptions = 0
    for b in range(base_size):
        # A triangle using z deletes one base edge after z is removed.
        if ok[b]:
            category = 0
        elif any(ok[b - e] for e in bits(b)):
            category = 1
        elif any(ok[b - t] for t in triangles if b & t == t):
            category = 2
        else:
            category = 3
        for g in range(b, total, base_size):
            classes[category] += 1
            if category < 3:
                assert tau[g] <= 2 * nu[g], g
            if category == 0:
                assert (tau[g] == 2 * nu[g]) == classified(g), g
                tight += tau[g] == 2 * nu[g]
                nonempty += 0 < tau[g] == 2 * nu[g]
        r = b | spokes
        if not ok[b] or tau[r] != 2 * nu[r] - 1:
            continue
        near += 1
        for y in base:
            e = edge[y][z]
            adjacent = any(b & edge[y][u] for u in base)
            for t in base:
                if t == y:
                    continue
                f = edge[y][t]
                if b & f:
                    if tau[r - e] == tau[r]:
                        # A minimum cover including e would save one on deletion.
                        pairs += 1
                        assert nu[r - e - f] == nu[r], (r, y, t)
                    continue
                if not ok[b | f]:
                    continue
                restored = r | f
                if tau[restored] == 2 * nu[r] and nu[restored - e] <= nu[r]:
                    exchanges += 1
                    if not classified(restored):
                        exceptions += 1
                        assert not (adjacent and any(b & edge[t][u] for u in base)), (r, y, t)
    assert sum(classes) == total
    print("All graphs by first applicable condition")
    print("one vertex, extra edge, extra triangle, outside", classes)
    print("Equality, including empty triangle sets", tight)
    print("Equality with at least one triangle", nonempty)
    print("Near-tight cones, incident pairs in Lemma 6", near, pairs)
    print("Ordered exchanges satisfying (1), of which unclassified", exchanges, exceptions)
    print("PASS")


if __name__ == "__main__":
    audit()
