"""Reproduce the nonmatching insertion counts in the blind review.

Each graph and each added set are masks of the labelled complete graph.
The program treats all old edges, including blocks of order two.
"""
from itertools import combinations


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def replay(n):
    vertices = range(n)
    edges = {pair: 1 << i for i, pair in enumerate(combinations(vertices, 2))}
    total = 1 << len(edges)

    def clique(group):
        return sum(edges[p] for p in combinations(group, 2))

    triangles = [clique(t) for t in combinations(vertices, 3)]
    fours = [clique(t) for t in combinations(vertices, 4)]
    stars = [sum(b for pair, b in edges.items() if v in pair) for v in vertices]
    matching = [all((s & g).bit_count() <= 1 for s in stars) for g in range(total)]
    present = [[t for t in triangles if g & t == t] for g in range(total)]
    nu = [0] * total
    tau = [0] * total
    blocks = {}
    for g, triples in enumerate(present):
        if triples:
            nu[g] = 1 + max(nu[g ^ t] for t in triples)
            tau[g] = 1 + min(tau[g ^ b] for b in bits(triples[0]))
        if any((g & c).bit_count() == 5 for c in fours):
            continue
        # Every old edge and all its triangles generate its maximal clique.
        parts = set()
        for b in bits(g):
            supported = b
            for t in triples:
                if t & b:
                    supported |= t
            group = [v for v in vertices if stars[v] & supported]
            block = clique(group)
            assert block & g == block
            parts.add((block, len(group)))
        blocks[g] = parts

    def eligible(g, added, old):
        # A new triangle must use exactly one added edge, and contributes
        # one incidence at each of its two old edges.
        once = twice = 0
        for t in present[g]:
            if t & added:
                spokes = t & old
                if spokes.bit_count() != 2 or spokes & twice:
                    return False
                twice |= once & spokes
                once |= spokes
        return all((block & once).bit_count() + (block & twice).bit_count() <= size
                   for block, size in blocks[old])

    count = 0
    for g in range(total):
        added = g
        while added:
            old = g ^ added
            if not matching[added] and old in blocks and eligible(g, added, old):
                assert tau[g] <= 2 * nu[g], (g, added)
                count += 1
            added = (added - 1) & g
    return count


if __name__ == "__main__":
    for order, expected in [(5, 8577), (6, 986785)]:
        result = replay(order)
        print(order, "vertices,", result, "nonmatching pairs")
        assert result == expected
