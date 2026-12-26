"""Independent exhaustive endpoint test and expanded-link witness search."""
from itertools import combinations

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

# Ordered images of 0, ..., n-1 under the relabelings to the two masks
# from Shi's reduce_jointgen.cpp, pinned and described in README.md.
IMAGES = {
    9: (27632108976, [1, 2, 5, 6, 3, 4, 8, 7, 0]),
    11: (14700557038805280, [9, 10, 3, 4, 7, 8, 5, 6, 0, 2, 1]),
}


def make_link(lengths):
    parts = [1, 1, 4, 4, 2, 2, 0, 3]
    edges = [(x, y) for x, y in combinations(range(8), 2)
             if (parts[x] - parts[y]) % 5 in (1, 4)]
    starts = [2] if len(lengths) == 1 else [0, 2, 4]
    n = 8
    for x, d in zip(starts, lengths):
        path = [x] + list(range(n, n + d - 1)) + [x+1]
        edges.extend(zip(path, path[1:]))
        n += d-1
    return edges, n


def verify(lengths):
    edges, n = make_link(lengths)
    short = max(lengths) == 2
    if short:
        mask, image = IMAGES[n]
        assert sorted(image) == list(range(n))
        mapped = [sorted((image[x], image[y])) for x, y in edges]
        assert sum(1 << (b*(b-1)//2+a) for a, b in mapped) == mask
    vertices = range(n)
    indices = range(len(edges))
    incident = [sum(1 << i for i, e in enumerate(edges) if v in e) for v in vertices]

    def met(subset):
        bits = 0
        for v in subset:
            bits |= incident[v]
        return bits

    counts = []
    for m in range(1, n//2 + 1):
        # A cover by at most m vertices can be padded to exactly m.
        covers = {met(q): q for q in combinations(vertices, m)}
        total = 0
        for chosen in combinations(indices, m):
            ends = {v for i in chosen for v in edges[i]}
            if len(ends) != 2*m:
                continue
            total += 1
            target = met(ends) if short else (1 << len(edges)) - 1
            target &= ~sum(1 << i for i in chosen)
            for mask, q in covers.items():
                if target & ~mask == 0:
                    assert not short, (chosen, q)
                    print(lengths, "M", [edges[i] for i in chosen], "Q", q)
                    return
        counts.append(total)
    assert short and sum(counts) == {9: 198, 11: 690}[n]
    print(lengths, "Shi mask", IMAGES[n][0], "excluded by size", counts)


for profile in [(2,), (2, 2, 2), (4,), (4, 2, 2), (2, 4, 2), (2, 2, 4)]:
    verify(profile)
