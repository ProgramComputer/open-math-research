"""Independent bounded checks of the analytic proof's elementary graph facts."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def check():
    counts = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        touch = [sum(1 << i for i, e in enumerate(pairs) if any(q >> v & 1 for v in e))
                 for q in range(1 << n)]
        triangles = [sum(1 << pairs.index(e) for e in combinations(t, 2))
                     for t in combinations(range(n), 3)]
        for graph in range(1 << len(pairs)):
            matchings = [(0, 0)]
            for i, (a, b) in enumerate(pairs):
                if graph >> i & 1:
                    vertices = (1 << a) | (1 << b)
                    matchings += [(m | (1 << i), occupied | vertices)
                                  for m, occupied in tuple(matchings) if not occupied & vertices]
            mu = max(m.bit_count() for m, _ in matchings)
            packs = {0}
            for triangle in triangles:
                if graph & triangle == triangle:
                    packs |= {used | triangle for used in tuple(packs) if not used & triangle}
            qvalue = min(used.bit_count()//3 + q.bit_count()
                         for used in packs for q in range(1 << n)
                         if not (graph ^ used) & ~touch[q])
            assert qvalue <= mu + (n == 5)
            if n <= 4:
                assert any(q.bit_count() <= m.bit_count() and not (graph ^ m) & ~touch[q]
                           for m, _ in matchings for q in range(1 << n))
            counts[f"graphs_order_{n}"] += 1
    # Every partition of four tips into two parent pairs, with or without
    # the detached private triangle. Vertex0,1 are the other centers.
    partitions = [((2, 3), (4, 5)), ((2, 4), (3, 5)), ((2, 5), (3, 4))]
    exceptions = 0
    for pair_p, pair_q in partitions:
        for detached in (False, True):
            n = 11 if detached else 8
            link = set(combinations(range(6), 2)) - {(2, 3), (4, 5)}
            link |= {(v, 6) for v in pair_p} | {(v, 7) for v in pair_q}
            if detached:
                link |= set(combinations((8, 9, 10), 2))
            first, second = next((p, q) for p in pair_p for q in pair_q
                                 if (p < 4) != (q < 4))
            remaining = sorted({2, 3, 4, 5}-{first, second})
            matching = {(0, 1), (first, 6), (second, 7), tuple(remaining)}
            assert len({v for e in matching for v in e}) == 8
            apex = n
            graph = link | {(v, apex) for v in range(n)}
            packing = [(a, b, apex) for a, b in matching]
            selected = matching | {(v, apex) for v in (2, 3, 4, 5)}
            marked = {(v, apex) for v in range(8)}
            spent = set()
            for triangle in packing:
                boundary = set(combinations(sorted(triangle), 2))
                assert boundary <= graph and not boundary & spent
                spent |= boundary
            assert spent-marked <= selected and len(selected) == 2*len(packing) == 8
            for a, b in link:
                if a < 8 or b < 8:
                    assert {(a, b), (a, apex), (b, apex)} & selected
            exceptions += 1
    return dict(verdict="pass", elementary_graphs=sum(counts.values()),
                counts=dict(counts), q_bounds="q<=mu through order4; q<=mu+1 through order5",
                WKE_graphs_through_order4=76, labelled_exception_component_checks=exceptions)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = check()
    if args.output:
        args.output.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))
