"""Exact tests for the two alternative leg-cut savings. Run with assertions on."""
from itertools import combinations
from math import comb


def vertices(mask, n=5):
    return [v for v in range(n) if (mask >> v) & 1]


def gain(d):
    if not d:
        return 0
    # Scale by 32 for graphs with five vertices.
    return d * comb(d - 1, (d - 1) // 2) * (32 >> d)


def stars(graph, subsets):
    adjacency = [0] * 5
    for edge in graph:
        a, b = vertices(edge)
        adjacency[a] |= 1 << b
        adjacency[b] |= 1 << a
    count = 0
    for free in subsets:
        if any(free & e == e for e in graph):
            continue
        centers = vertices(free)
        rest = [e for e in graph if not free & e]
        paid = 0
        for bits in subsets:
            paid += sum(not cut(e, bits) for e in rest)
            for v in centers:
                m = adjacency[v]
                paid += min((m & bits).bit_count(), (m & ~bits).bit_count())
        assert paid == 16 * len(graph) - sum(gain(adjacency[v].bit_count()) for v in centers)
        count += 1
    return count


def cut(e, bits):
    return (bits & e).bit_count() == 1


def partitions(n):
    if n == 0:
        yield []
        return
    b = 1 << (n - 1)
    for part in partitions(n - 1):
        yield part + [b]
        for i, block in enumerate(part):
            yield part[:i] + [block | b] + part[i + 1:]


def blocks(edges, subsets):
    count = 0
    for part in partitions(5):
        flips = [0]
        roots = sum(b & -b for b in part)
        for b in part:
            flips += [x ^ b for x in flips]
        for bits in subsets:
            # A representative root per block sees every assignment once.
            assert len({(bits ^ f) & roots for f in flips}) == len(flips)
            for e in edges:
                internal = any(e & b == e for b in part)
                paid = sum(not cut(e, bits ^ f) for f in flips)
                if internal:
                    assert paid == len(flips) * int(not cut(e, bits))
                else:
                    assert 2 * paid == len(flips)
                count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please enable assertions")
    for d in range(1, 19):
        twice = sum(abs(d - 2 * x.bit_count()) for x in range(1 << d))
        assert twice == 2 * d * comb(d - 1, (d - 1) // 2)
    edges = [(1 << u) | (1 << v) for u, v in combinations(range(5), 2)]
    subsets = range(32)
    cases = sum(stars([edges[i] for i in vertices(m, len(edges))], subsets)
                for m in range(1 << len(edges)))
    print("Degree tests", d, "graphs", 1 << len(edges), "independent sets", cases)
    print("Block edge tests", blocks(edges, subsets))
