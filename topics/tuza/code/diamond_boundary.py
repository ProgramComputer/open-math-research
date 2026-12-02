"""Verify the private-side alternative and the two prescribed-pair core certificates."""

import argparse
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path


def private_graphs(n):
    """Visit every graph mask, taking one representative per relabeling orbit."""
    edges = list(combinations(range(n), 2))
    index = {edge: i for i, edge in enumerate(edges)}
    edge_permutations = []
    for k in range(n - 1):
        swap = list(range(n))
        swap[k], swap[k + 1] = swap[k + 1], swap[k]
        edge_permutations.append([1 << index[tuple(sorted((swap[a], swap[b])))] for a, b in edges])
    seen = set()
    for seed in range(1 << len(edges)):
        if seed in seen:
            continue
        seen.add(seed)
        todo = [seed]
        while todo:
            mask = todo.pop()
            occupied = [i for i in range(len(edges)) if mask & (1 << i)]
            for perm in edge_permutations:
                image = sum(perm[i] for i in occupied)
                if image not in seen:
                    seen.add(image)
                    todo.append(image)
        yield [e for i, e in enumerate(edges) if seed & (1 << i)]


def attached(n, adjacency, contacts):
    reached = {b for b in contacts if b >= 0}
    todo = list(reached)
    while todo:
        for b in adjacency[todo.pop()]:
            if b not in reached:
                reached.add(b)
                todo.append(b)
    return len(reached) == n


def deficits(n, edges):
    """Minimum |Q|-|M| for forbidden tip sets {first}, {second}, {both}."""
    full = (1 << (n + 2)) - 1
    edge_masks = [(1 << a) | (1 << b) for a, b in edges]

    @lru_cache(None)
    def matching_size(available):
        if not available:
            return 0
        first = available & -available
        best = matching_size(available ^ first)
        for mask in edge_masks:
            if mask & first and mask & available == mask:
                best = max(best, 1 + matching_size(available ^ mask))
        return best

    best = [n] * 3  # Selecting every private spoke and packing nothing is admissible.
    for q in range(1 << n):
        required = [mask for mask in edge_masks if not mask & q]
        occupied = 0
        for mask in required:
            occupied |= mask
        if occupied.bit_count() != 2 * len(required):
            continue
        for i, forbidden in enumerate((1 << n, 2 << n, 3 << n)):
            if not forbidden & occupied:
                extra = matching_size(full & ~(occupied | forbidden))
                best[i] = min(best[i], q.bit_count() - len(required) - extra)
    return tuple(best)


def side_check():
    orders = []
    histogram = Counter()
    for n in range(7):
        admissible = 0
        classes = 0
        for internal in private_graphs(n):
            adjacency = [set() for _ in range(n)]
            for a, b in internal:
                adjacency[a].add(b)
                adjacency[b].add(a)
            if any(len(row) > 4 for row in adjacency):
                continue
            classes += 1
            for contacts in product(range(-1, n), repeat=2):
                if any(len(adjacency[b]) + contacts.count(b) > 4 for b in range(n)):
                    continue
                if not attached(n, adjacency, contacts):
                    continue
                edges = internal + [(b, n + j) for j, b in enumerate(contacts) if b >= 0]
                first, second, both = deficits(n, edges)
                if max(first, second) > 1 or (min(first, second) > 0 and both > 1):
                    raise ValueError((n, internal, contacts, first, second, both))
                admissible += 1
                histogram[first, second, both] += 1
        orders.append(dict(private_vertices=n, private_graph_classes=classes, patterns=admissible))
    return orders, histogram


def check_cores():
    edges = set(combinations(range(6), 2)) - {(4, 5)}
    triangles = [t for t in combinations(range(6), 3) if set(combinations(t, 2)) <= edges]
    templates = [
        ([(0, 1, 3), (0, 2, 5), (1, 2, 4)], [(0, 1), (0, 3), (1, 3), (2, 4), (2, 5)]),
        ([(0, 2, 5), (0, 3, 4), (1, 2, 4), (1, 3, 5)],
         [(0, 1), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5)]),
    ]
    result = []
    for packing, cover in templates:
        used = [e for t in packing for e in combinations(t, 2)]
        if len(set(used)) != len(used) or not set(used) <= edges or not set(cover) <= edges:
            raise ValueError("invalid core edges or packing")
        if any(min(e) >= 2 and e not in cover for e in used):
            raise ValueError("spent edge outside both marked vertices")
        if any(min(t) < 2 and set(combinations(t, 2)).isdisjoint(cover) for t in triangles):
            raise ValueError("uncovered core triangle")
        forbidden = [[b for b in (4, 5) if (v, b) in used] for v in (0, 1)]
        result.append(dict(packing=packing, cover=cover, forbidden_tips=forbidden,
                           available_budget=2 * len(packing) - len(cover)))
    if [(t['forbidden_tips'], t['available_budget']) for t in result] != [
        ([[5], [4]], 1), ([[4, 5], [4, 5]], 2)
    ]:
        raise ValueError("unexpected template interface")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    orders, histogram = side_check()
    result = dict(orders=orders, patterns=sum(histogram.values()),
                  deficit_triples=[dict(deficits=k, count=v) for k, v in sorted(histogram.items())],
                  cores=check_cores())
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{result['patterns']} admissible side patterns; {len(histogram)} deficit triples; two core certificates")


if __name__ == "__main__":
    main()
