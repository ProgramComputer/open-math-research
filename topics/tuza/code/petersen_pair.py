#!/usr/bin/env python3
"""Construct and exactly check a two-Petersen-link reduction certificate.

This is a prerequisite from Kandasamy's degree-ten argument, not a novelty claim.
The certificate is constructed independently, without copying the paper's figure.
"""
import argparse
import json
from itertools import combinations
from pathlib import Path


def local_graph():
    labels = list(combinations(range(5), 2))
    root = (0, 1)
    common = [v for v in labels if not set(v) & set(root)]
    private = [v for v in labels if v != root and v not in common]
    edges = {(0, 1)}
    for center, other, offset in [(0, 1, 5), (1, 0, 11)]:
        mapping = {root: other}
        mapping.update({v: 2 + i for i, v in enumerate(common)})
        mapping.update({v: offset + i for i, v in enumerate(private)})
        edges.update(tuple(sorted((center, mapping[v]))) for v in labels)
        for x, y in combinations(labels, 2):
            if not set(x) & set(y):
                edges.add(tuple(sorted((mapping[x], mapping[y]))))
    return sorted(edges)


def triangles(edges):
    e = set(map(tuple, edges))
    return [t for t in combinations(range(17), 3)
            if all(tuple(sorted(x)) in e for x in combinations(t, 2))]


def search(edges):
    index = {e: i for i, e in enumerate(edges)}
    ts = [t for t in triangles(edges) if 0 in t or 1 in t]
    tm = [sum(1 << index[e] for e in combinations(t, 2)) for t in ts]
    outside = sum(1 << i for i, (a, b) in enumerate(edges) if a > 1)
    central = ts.index((0, 1, 2))

    def cover(remaining, budget):
        if not remaining:
            return 0
        if budget <= 0:
            return None
        # An edge-disjoint subfamily supplies a safe hitting-set lower bound.
        used = 0
        lower = 0
        for t in remaining:
            if not used & t:
                used |= t
                lower += 1
        if lower > budget:
            return None
        t = min(remaining, key=int.bit_count)
        choices = []
        while t:
            e = t & -t
            t ^= e
            choices.append(e)
        choices.sort(key=lambda e: -sum(bool(e & x) for x in remaining))
        for e in choices:
            sub = cover(tuple(x for x in remaining if not x & e), budget - 1)
            if sub is not None:
                return e | sub
        return None

    def pack(chosen, used, start):
        if len(chosen) == 7:
            forced = used & outside
            x = cover(tuple(t for t in tm if not t & forced), 14 - forced.bit_count())
            if x is not None:
                return chosen, forced | x
            return None
        for i in range(start, len(ts)):
            if i != central and not used & tm[i]:
                result = pack(chosen + [i], used | tm[i], i + 1)
                if result:
                    return result
        return None

    result = pack([central], tm[central], 0)
    if result is None:
        raise RuntimeError("no seven-triangle certificate found")
    chosen, x = result
    return {"vertices": 17, "centers": [0, 1], "edges": edges,
            "packing": [ts[i] for i in chosen],
            "cover": [e for i, e in enumerate(edges) if x >> i & 1]}


def check(c):
    edges = set(map(tuple, c["edges"]))
    u = set(c["centers"])
    packed = set()
    for t in c["packing"]:
        assert len(set(t)) == 3
        te = set(combinations(sorted(t), 2))
        assert te <= edges and not te & packed
        packed |= te
    x = set(map(tuple, c["cover"]))
    assert x <= edges and len(x) <= 2 * len(c["packing"])
    assert all(e in x for e in packed if not set(e) & u)
    assert all(set(combinations(t, 2)) & x for t in triangles(edges) if set(t) & u)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    c = search(local_graph())
    check(c)
    s = json.dumps(c, indent=2) + "\n"
    if args.output:
        args.output.write_text(s)
    print(s)
