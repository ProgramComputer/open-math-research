"""Independent finite check of the shared singleton lemma in five.md.

Enumerate graphs and resource lists up to permutations of resources. A
resource's eligible vertices are a bit mask. Omit empty masks, which change
neither side. Repeated masks are allowed and represent different resources.
No path exchanges or matching algorithm enter the direct maximization.
"""

from itertools import combinations, combinations_with_replacement
from math import comb


def singletons(vertices, limit):
    """For each list of resources, return all legal sets of singletons."""
    order = 1 << len(vertices)
    for size in range(limit + 1):
        for masks in combinations_with_replacement(range(1, order), size):
            possible = {0}
            for mask in masks:
                # Leave this resource idle or assign it to one eligible vertex.
                possible |= {s | v for s in possible for v in vertices
                             if v & mask and not v & s}
            touched = [sum(bool(s & m) for m in masks) for s in range(order)]
            yield masks, possible, touched


def star_counts(vertices, edges):
    """Maximum number covered on each vertex set by disjoint 2- or 3-blocks."""
    blocks = {x | y for x, y in edges}
    # Any triple spanning two or three edges contains a two-leaf star.
    for triple in combinations(vertices, 3):
        w = sum(triple)
        if sum((w & (x | y)) == (x | y) for x, y in edges) >= 2:
            blocks.add(w)
    best = [0] * (1 << len(vertices))
    for s in range(1, len(best)):
        for w in blocks:
            if s & w == w:
                best[s] = max(best[s], w.bit_count() + best[s ^ w])
    return best


def deficiency_terms(vertices, edges):
    """Independent-set and unrestricted Hall terms before resource charges."""
    for s in range(1 << len(vertices)):
        neighbors = set()
        for x, y in edges:
            if s & x:
                neighbors.add(y)
            if s & y:
                neighbors.add(x)
        independent = not any(s & v for v in neighbors)
        yield s, s.bit_count() - 2 * len(neighbors), independent


def audit(n, limit):
    vertices = tuple(1 << i for i in range(n))
    pairs = list(combinations(vertices, 2))
    profiles = list(singletons(vertices, limit))
    full = (1 << n) - 1
    tested = 0
    for g in range(1 << len(pairs)):
        edges = [p for i, p in enumerate(pairs) if g & (1 << i)]
        stars = star_counts(vertices, edges)
        terms = list(deficiency_terms(vertices, edges))
        independent = [(s, d) for s, d, ok in terms if ok]
        for masks, possible, touched in profiles:
            covered = max(s.bit_count() + stars[full ^ s] for s in possible)
            deficit = max(d - touched[s] for s, d in independent)
            hall = max(d - touched[s] for s, d, _ in terms)
            assert n - covered == deficit == hall, (n, edges, masks, covered, deficit, hall)
            tested += 1
    assert tested == (1 << comb(n, 2)) * comb(full + limit, limit)
    print(n, limit, tested)
    return tested


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions when running the audit.")
    print("vertices max_resources instances")
    total = sum(audit(n, 4 if n < 5 else 2) for n in range(6))
    print("PASS", total)
