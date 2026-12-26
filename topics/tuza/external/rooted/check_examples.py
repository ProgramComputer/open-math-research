"""Finite cross-check of the cover constructions in the rooted packing note.

Use all six-vertex simple graphs up to vertex relabeling. Add isolated
vertices to obtain each smaller example. Python 3.10+, standard library.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product

V = range(6)
edges = {e: 1 << i for i, e in enumerate(combinations(V, 2))}
# Edge sets are bit masks. Adding disjoint masks gives their union.
triangles = [sum(edges[e] for e in combinations(t, 2)) for t in combinations(V, 3)]


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def graphs():
    """Delete every relabeling of a representative from the remaining masks."""
    maps = [[edges[tuple(sorted((p[a], p[b])))] for a, b in edges] for p in permutations(V)]
    remaining = set(range(1 << len(edges)))
    for g in range(1 << len(edges)):
        if g in remaining:
            indices = [i for i in range(len(edges)) if g >> i & 1]
            remaining.difference_update(sum(m[i] for i in indices) for m in maps)
            yield g
    assert not remaining


def packings(rows, used=0):
    yield ()
    for i, t in enumerate(rows):
        if not t & used:
            for rest in packings(rows[i+1:], used | t):
                yield (t,) + rest


@cache
def covers(g):
    rows = [r for r in triangles if r & g == r]
    result = []
    c = g
    while True:
        if all(c & r for r in rows):
            result.append(c)
        if not c:
            return result
        c = (c - 1) & g


def lifts(p, d, rows, thin):
    # All first arcs toward d in the reversed breadth-first search.
    dist = {d: 0}
    omitted = {}
    for i in range(1, len(p)):
        for a in p:
            if a in dist:
                continue
            choices = {a & r for r in rows if r not in p and a & r & thin
                       and any(b & r for b in p if dist.get(b) == i - 1)}
            if choices:
                dist[a] = i
                omitted[a] = choices
    for x in product(*omitted.values()):
        yield sum(dist.keys()), sum(x)


def cheaper(g, rows, f, retained):
    # Directly test the allowed deletions and replacements. An inserted
    # edge already in f would also permit a single deletion.
    for e in bits(retained):
        if all((f ^ e) & r for r in rows):
            return "delete"
    for e, h in combinations(bits(retained), 2):
        for x in bits(g & ~f):
            if all(((f ^ e ^ h) | x) & r for r in rows):
                return "replace"
    return None


def reduction(rows, packing, bought):
    # Verify the entire hypothesis needed to combine with a residual cover.
    used = 0
    for a in packing:
        assert a in rows and not (a & used)
        used |= a
    assert bought.bit_count() <= 2 * len(packing)
    assert all(r & bought for r in rows if r & used)


def paths(counts, rows, thin, path):
    # Stop at the first closing edge. No other nonconsecutive pair meets.
    d = len(path) - 1
    if d >= 2 and path[0] & path[-1]:
        if path[0] > path[-1]:
            return
        if d % 2 == 0:
            pack = path[1::2]
            base = path[0] & path[-1]
            for i in range(1, d, 2):
                base |= path[i] & ~(path[i-1] | path[i+1])
            options = [[path[i] & path[j] for j in (i-1, i+1)] for i in range(2, d, 2)]
            for contacts in product(*options):
                reduction(rows, pack, base | sum(contacts))
                counts["even_path_choices"] += 1
        else:
            pack = path[0::2]
            bought = sum(path[i] & ~path[i+1] for i in range(0, d, 2))
            reduction(rows, pack, bought)
            counts["odd_paths"] += 1
        return
    for r in rows:
        if r in path or not (r & path[-1] & thin) or any(a & r for a in path[1:-1]):
            continue
        paths(counts, rows, thin, path + [r])


def alternating(counts, rows, thin, p, left, right, heavy):
    # Test all simple alternating cycles using at least one heavy transition.
    # Start at the smallest of the left triangles to remove rotations.
    a = left[-1]
    for r in rows:
        if r in p or r in right or not (a & r & thin):
            continue
        for b in p:
            if b == a or b < left[0] or not (r & b):
                continue
            crosses = heavy or not (r & b & thin)
            if b == left[0] and crosses:
                reduction(rows, left, sum(x & ~y for x, y in zip(left, right + [r])))
                counts["heavy_cycles"] += 1
            elif b not in left:
                alternating(counts, rows, thin, p, left + [b], right + [r], crosses)


def check(counts, g):
    rows = [r for r in triangles if r & g == r]
    degree = {e: sum(1 for r in rows if e & r) for e in bits(g)}
    thin = sum(e for e, n in degree.items() if n == 2)
    for r in rows:
        paths(counts, rows, thin, [r])
    families = list(packings(rows))
    optimum = max(map(len, families))
    for p in families:
        for d in p:
            alternating(counts, rows, thin, p, [d], [], False)
            for q, drops in lifts(p, d, rows, thin):
                counts["lifts"] += 1
                retained = q ^ drops
                assert retained.bit_count() == 2 * (q.bit_count() // 3) + 1
                assert all(retained & r for r in rows if q & r)
                if len(p) != optimum:
                    continue
                rest = sum(p) ^ q
                for c in covers(g ^ q):
                    counts["maximum_with_cover"] += 1
                    f = retained | c
                    assert all(f & r for r in rows)
                    action = cheaper(g, rows, f, retained)
                    counts[action or "obstruction"] += 1
                    if not rest and not c:
                        counts["rooted_with_empty_cover"] += 1
                        assert action and f.bit_count() == 2 * optimum + 1
                    if action:
                        continue
                    exits = []
                    for e in bits(retained):
                        sole = [r for r in rows if r & f == e]
                        assert sole
                        if any(r & drops for r in sole):
                            continue
                        if any(r & rest and not r & c
                               and all(degree[h] >= 3 for h in bits(r & rest)) for r in sole):
                            exits.append(e)
                    assert len(exits) >= 2


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    counts = Counter()
    for g in graphs():
        counts["graphs"] += 1
        check(counts, g)
    assert counts["graphs"] == 156
    for name, total in sorted(counts.items()):
        print(name, total)
