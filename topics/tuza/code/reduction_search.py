#!/usr/bin/env python3
"""Exact local reduction optimization for small blocks (standard library).

Returns min(|X|-2|S|), where S is any triangle packing, X meets all
triangles at the marked vertices U, and X contains every spent edge
outside U. Exponential; intended for small blocks, not arbitrary graphs.
"""
import json
from functools import lru_cache
from itertools import combinations


def optimize(n, edge_list, centers):
    edges = sorted(set(tuple(sorted(e)) for e in edge_list))
    index = {e: i for i, e in enumerate(edges)}
    es = set(edges)
    ts = [t for t in combinations(range(n), 3)
          if set(combinations(t, 2)) <= es]
    tm = [sum(1 << index[e] for e in combinations(t, 2)) for t in ts]
    u = set(centers)
    targets = tuple(tm[i] for i, t in enumerate(ts) if set(t) & u)
    outside = sum(1 << i for i, e in enumerate(edges) if not set(e) & u)

    @lru_cache(None)
    def cover(remaining):
        if not remaining:
            return 0
        t = remaining[0]
        best = None
        while t:
            e = t & -t
            t ^= e
            c = e | cover(tuple(r for r in remaining if not r & e))
            if best is None or c.bit_count() < best.bit_count():
                best = c
        return best

    # The used-edge set determines all permissible extensions. Every packing
    # using the same edges has the same size and the same forced cover edges.
    # Deduplicate this state, and try every still edge-disjoint triangle.
    state = {0: ()}
    frontier = [0]
    while frontier:
        used = frontier.pop()
        packing = state[used]
        for i, t in enumerate(tm):
            nxt = used | t
            if not used & t and nxt not in state:
                state[nxt] = packing + (i,)
                frontier.append(nxt)
    optimum = None
    for used, packing in state.items():
        forced = used & outside
        x = forced | cover(tuple(t for t in targets if not t & forced))
        score = x.bit_count() - 2 * len(packing)
        if optimum is None or score < optimum[0]:
            optimum = (score, packing, x)
    score, packing, x = optimum
    return {"vertices": n, "edges": edges, "centers": list(centers),
            "triangle_count": len(ts), "target_triangle_count": len(targets),
            "packing_edge_states": len(state), "minimum_deficit": score,
            "packing": [ts[i] for i in packing],
            "cover": [e for i, e in enumerate(edges) if x >> i & 1]}


def examples():
    k6 = list(combinations(range(6), 2))
    octa = [(i, j) for i, j in combinations(range(1, 7), 2) if (i-1)//2 != (j-1)//2]
    cone = [(0, i) for i in range(1, 7)] + octa
    return {"K6_two_centers": optimize(6, k6, [0, 1]),
            "octahedron_cone_one_center": optimize(7, cone, [0])}


if __name__ == "__main__":
    print(json.dumps(examples(), indent=2))
