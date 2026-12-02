"""Exterior graphs and tip contacts at one center of a seven-vertex block."""
from itertools import combinations, permutations, product

SLOTS = range(5)
EXTERIOR_EDGES = list(combinations(SLOTS, 2))
SLOT_ACTIONS = []
for p in permutations(SLOTS):
    vertex_images = [sum(1 << p[i] for i in SLOTS if mask >> i & 1) for mask in range(32)]
    edge_images = [1 << EXTERIOR_EDGES.index(tuple(sorted((p[a], p[b])))) for a,b in EXTERIOR_EDGES]
    SLOT_ACTIONS.append((vertex_images, edge_images))


def site_domain(missing, tip_symmetries):
    """First fix the exterior graph, then quotient the contact lists by its stabilizer."""
    n = len(tip_symmetries[0])
    capacities = [sum(b in e for e in missing) for b in range(n)]
    choices = [[t for t in range(32) if t.bit_count() <= cap] for cap in capacities]
    seen_graphs = set()
    for graph in range(1024):
        if graph in seen_graphs:
            continue
        edges = [i for i in range(10) if graph >> i & 1]
        degrees = [sum(a in EXTERIOR_EDGES[j] for j in edges) for a in SLOTS]
        stabilizer = []
        for vertex_images,edge_images in SLOT_ACTIONS:
            image = sum(edge_images[j] for j in edges)
            seen_graphs.add(image)
            if image == graph:
                stabilizer.append(vertex_images)
        seen = set()
        for parents in product(*choices):
            if parents in seen:
                continue
            seen.update(tuple(mapping[parents[b]] for b in perm)
                        for mapping in stabilizer for perm in tip_symmetries)
            counts = [degrees[a] + sum(mask >> a & 1 for mask in parents) for a in SLOTS]
            if all(k == 0 or 2 <= k <= 5 for k in counts):
                yield (graph,*parents)
