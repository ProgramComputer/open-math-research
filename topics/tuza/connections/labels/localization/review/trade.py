"""Reconstruct small linear triangle systems by adding one owner at a time."""
from collections import Counter
from itertools import combinations, permutations, product

# Each vertex is named by the bit mask of its incident owners.
# Equal masks are retained as separate vertices.
def extend(systems, r):
    out = set()
    bit = 1 << (r-1)
    for vertices in systems:
        for n in range(4):
            for old in combinations(range(len(vertices)), n):
                if any(vertices[i] & vertices[j] for i, j in combinations(old, 2)):
                    continue
                new = list(vertices) + [bit] * (3-n)
                for i in old:
                    new[i] |= bit
                out.add(tuple(sorted(new)))
    return out


def edges(triangle):
    return frozenset(combinations(sorted(triangle), 2))


def cost_table(rows):
    # Compute exact costs for arbitrary demand subsets by buying edges.
    # A purchase removes all demands using the edge.
    masks = {sum(1 << j for j, row in enumerate(rows) if e in row)
             for e in set().union(*rows)}
    best = [0]
    for s in range(1, 1 << len(rows)):
        best.append(1 + min(best[s & ~m] for m in masks if m & s))
    return best


def canonical(vertices, centers):
    r = len(centers)
    # Relabel owners. At each vertex record both incidence and the owners
    # designating this vertex as opposite their prescribed edge.
    marks = [sum(1 << j for j, x in enumerate(centers) if x == v)
             for v in range(len(vertices))]
    def code(p):
        def relabel(mask):
            return sum(1 << p[i] for i in range(r) if mask >> i & 1)
        return tuple(sorted((relabel(a), relabel(b)) for a, b in zip(vertices, marks)))
    return min(code(p) for p in permutations(range(r)))


def trade(owners, rows):
    # Search directly for four new faces covering exactly four old faces.
    for part in combinations(owners, 4):
        target = set().union(*(edges(o) for o in part))
        candidates = [q for q in rows if q <= target]
        for alt in combinations(candidates, 4):
            if target == set().union(*alt):
                assert len(target) == 12
                assert len(set().union(*part)) == 6
                return True
    return False


def check(r, systems):
    counts, failures, forms = Counter(), Counter(), set()
    for vertices in sorted(systems):
        owners = [tuple(v for v, m in enumerate(vertices) if m >> i & 1) for i in range(r)]
        assert all(len(o) == 3 for o in owners)
        graph = set().union(*(edges(o) for o in owners))
        assert len(graph) == 3*r
        rows = [edges(t) for t in combinations(range(len(vertices)), 3)
                if t not in owners and edges(t) <= graph]
        table = cost_table(rows)
        choices = []
        for o in owners:
            row = []
            for x in o:
                e, = edges(set(o) - {x})
                row.append((x, sum(1 << j for j, q in enumerate(rows) if e in q)))
            choices.append(row)
        for selection in product(*choices):
            live = (1 << len(rows)) - 1
            for _, killed in selection:
                live &= ~killed
            b = table[live]
            counts[b] += 1
            if 2*b > r:
                failures[vertices] += 1
                assert r == 5 and b == 3
                assert sorted(v.bit_count() for v in vertices) == [1, 2, 2, 2, 2, 3, 3]
                assert trade(owners, rows)
                forms.add(canonical(vertices, [x for x, _ in selection]))
    assert sum(counts.values()) == 3**r * len(systems)
    print(f'r={r}, systems={len(systems)}, choices={sum(counts.values())}, b={sorted(counts.items())}')
    if failures:
        print('Systems with an exception:', len(failures))
        print('Exception counts per system:', sorted(Counter(failures.values()).items()))
        print('Forms including prescribed positions:', len(forms))
        print('All exceptions admit a four-owner trade.')
        assert len(forms) == 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled')
    family = {()}
    for r in range(1, 6):
        family = extend(family, r)
        check(r, family)
