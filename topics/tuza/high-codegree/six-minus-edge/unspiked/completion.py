"""Check the two terminal rooted-link graphs inside arbitrary ambient graphs."""

import json
from collections import Counter
from itertools import combinations, product
from pathlib import Path

here = Path(__file__).resolve().parent


def edge(u, v):
    return (u, v) if u < v else (v, u)


def block(sites):
    core = set(range(6))
    known = {p for p in combinations(range(6), 2) if p != (4, 5)}
    grouped = []
    for ctr, (a, b, z, m) in enumerate(sites):
        offset = 6 + 6 * ctr
        colors = [0] * (6 - a - b - z) + [1] * a + [2] * b + [3] * z
        private = set()
        for i, color in enumerate(colors):
            for t in range(2):
                if color & 1 << t:
                    known.add((4 + t, offset + i))
                    private.add(offset + i)
        for k, (i, j) in enumerate(combinations(range(6), 2)):
            if m & (1 << k):
                known.add((offset + i, offset + j))
                private.update((offset + i, offset + j))
        known.update((ctr, x) for x in private)
        grouped.append(private)
    tip_degree = [sum(t in e for e in known) for t in (4, 5)]
    assert tip_degree == [11, 11]
    private = set.union(*grouped)
    undecided = {
        edge(i, j)
        for left, right in combinations(grouped, 2)
        for i, j in product(left, right)
    }
    outside = 30
    # Outside all four complete center neighborhoods; both tips have full degree.
    extra = {(u, outside) for u in private}
    return core | private, known, undecided, extra


def violated(known):
    neighbors = [0] * 31
    for u, v in known:
        neighbors[u] |= 1 << v
        neighbors[v] |= 1 << u
    return any(s.bit_count() > 11 for s in neighbors) or any(
        (neighbors[u] & neighbors[v]).bit_count() > 5 for u, v in known
    )


def check(sites, tree):
    vertices, known, undecided, extra = block(sites)
    counts = Counter()

    def items(raw, n):
        out = []
        for r in raw:
            assert isinstance(r, list) and len(set(r)) == len(r) == n
            assert all(type(v) is int and v in vertices for v in r)
            out.append(tuple(sorted(r)))
        assert len(set(out)) == len(out)
        return out

    def visit(node, fixed, may, depth):
        if set(node) == {"impossible"}:
            assert node["impossible"] is True and violated(fixed)
            counts["infeasible"] += 1
            return
        assert not violated(fixed)
        if "edges" in node:
            assert set(node) == {"edges", "branches", "none"}
            questions = items(node["edges"], 2)
            assert (
                questions
                and set(questions) <= may
                and len(questions) == len(node["branches"])
            )
            counts["branches"] += 1
            visit(node["none"], fixed, may - set(questions), depth + 1)
            free = set(may)
            for q, answer in zip(questions, node["branches"]):
                free.remove(q)
                visit(answer, fixed | {q}, free, depth + 1)
            return
        assert (
            set(node) == {"P", "X", "optional", "insurance"} and not node["insurance"]
        )
        pack = items(node["P"], 3)
        known_buys = set(items(node["X"], 2))
        conditional = set(items(node["optional"], 2))
        used = [e for t in pack for e in combinations(t, 2)]
        assert pack and len(used) == len(set(used)) and set(used) <= fixed
        assert known_buys <= fixed and conditional <= may
        assert len(known_buys) + len(conditional) <= 2 * len(pack)
        for u, v in set(used) - known_buys:
            for w in vertices | {30}:
                if w in (u, v):
                    continue
                sides = {edge(u, w), edge(v, w)}
                if sides & (known_buys | conditional):
                    continue
                if sides <= fixed | may | extra:
                    assert violated(fixed | sides), ("uncovered", u, v, w)
        counts["literals"] += 1
        counts["packed triangles"] += len(pack)
        counts["maximum depth"] = max(counts["maximum depth"], depth)

    visit(tree, known, undecided, 0)
    return counts


def main():
    for idx, low in enumerate([7166, 23550]):
        sites = [(1, 1, 0, low)] + [(2, 2, 0, 15390)] * 3
        proof = json.loads((here.parent / f"zero-certificate-{idx}.json").read_text())
        print(low, dict(check(sites, proof)))


if __name__ == "__main__":
    main()
