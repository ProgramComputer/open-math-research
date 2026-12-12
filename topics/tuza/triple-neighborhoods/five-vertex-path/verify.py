"""Check positive bare-path templates and the exact saturated-mark obstruction."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path


def require(test, message):
    if not test:
        raise ValueError(message)


def boundary(vertices):
    return set(combinations(sorted(vertices), 2))


def graph(labels):
    # 0 is the hub; 1,2,3,4,5 are the rim in path order. The common triple
    # is 20,21,22. A page labelled j is vertex 6+j.
    edges = {(0, j) for j in range(1, 6)}
    for i, page in enumerate(labels):
        a, b = i + 1, i + 2
        edges.add((a, b))
        if page is not None:
            edges.update(((a, 6 + page), (b, 6 + page)))
    support = set().union(*edges)
    edges.update((v, t) for v in support for t in (20, 21, 22))
    vertices = sorted(set().union(*edges))
    triangles = [boundary(t) for t in combinations(vertices, 3) if boundary(t) <= edges]
    return edges, triangles


def positive(name, labels, record):
    edges, triangles = graph(labels)
    cover = set(map(tuple, record['cover']))
    packing = record['packing']
    used = set()
    for t in packing:
        e = boundary(t)
        require(len(t) == len(set(t)) == 3 and e <= edges and used.isdisjoint(e), 'invalid packing')
        used.update(e)
    marks = used - cover
    require(marks and len(cover) <= 2 * len(packing) and cover <= edges, 'budget or cover failure')
    for m in marks:
        incident = [t for t in triangles if m in t]
        require(len(incident) == 5 and all(t & cover for t in incident), 'unhit or unsaturated mark')
    print(f'{name}: {len(packing)} packed, {len(cover)} selected, {len(marks)} saturated marks')


def obstruction():
    edges, triangles = graph((0, None, 1, 1))
    ordered_edges = sorted(edges)
    t_edges = [sum(1 << ordered_edges.index(e) for e in t) for t in triangles]
    through = [sum(1 << j for j, t in enumerate(triangles) if e in t) for e in ordered_edges]
    saturated = sum(1 << j for j, t in enumerate(through) if t.bit_count() == 5)
    require((len(edges), len(triangles), saturated.bit_count()) == (38, 49, 10), 'wrong obstruction graph')
    require(all(2 <= q.bit_count() <= 5 for q in through), 'edge codegree outside range')

    def incident(edge_mask):
        out = 0
        while edge_mask:
            b = edge_mask & -edge_mask
            out |= through[b.bit_length()-1]
            edge_mask ^= b
        return out

    intersecting = [incident(mask) for mask in t_edges]
    forced = [mask & ~saturated for mask in t_edges]
    already_hit = [incident(mask) for mask in forced]
    packed_edges = [tuple(j for j in range(len(edges)) if mask & (1 << j)) for mask in t_edges]

    @lru_cache(None)
    def hit(needed, budget):
        if budget < 0:
            return False
        if not needed:
            return True
        if not budget:
            return False
        t = (needed & -needed).bit_length() - 1
        return any(hit(needed & ~through[j], budget - 1) for j in packed_edges[t])

    # The obstruction graph itself satisfies Tuza's inequality.
    transversal = {e for e in edges if e[1] < 20}
    require(len(transversal) == 14 and all(t & transversal for t in triangles), 'bad graph cover')
    witness = [(0, 1, 2), (0, 3, 4), (0, 5, 20), (1, 6, 20), (2, 3, 20), (2, 6, 21), (3, 7, 21), (4, 5, 7)]
    parts = [boundary(t) for t in witness]
    require(all(t <= edges for t in parts) and len(set().union(*parts)) == 24, 'bad eight-triangle packing')

    sizes = Counter()

    def visit(remaining, n, forced_count, touched, hit_by_forced):
        if n:
            sizes[n] += 1
            require(not hit(touched & ~hit_by_forced, 2*n - forced_count),
                    'found a saturated-mark reduction')
        while remaining:
            next_bit = remaining & -remaining
            remaining ^= next_bit
            t = next_bit.bit_length() - 1
            # Only later triangles remain, so every packing is visited once.
            visit(remaining & ~intersecting[t], n+1, forced_count+forced[t].bit_count(),
                  touched | intersecting[t], hit_by_forced | already_hit[t])

    visit((1 << len(triangles)) - 1, 0, 0, 0, 0)
    print(f'a-gap-bb: {sum(sizes.values()):,} nonempty packings, maximum size {max(sizes)}, zero admissible covers')


def main():
    states = {'end_distinct': (None, None, 0, 1),
              'middle_distinct': (None, 0, 1, None),
              'three_equal': (None, 0, 0, 0)}
    certificates = json.loads(Path(__file__).with_name('certificates.json').read_text())
    require(states.keys() == certificates.keys(), 'wrong positive templates')
    for name, labels in states.items():
        positive(name, labels, certificates[name])
    obstruction()


if __name__ == '__main__':
    main()
