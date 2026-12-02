"""Standard-library checker for the subquartic common-graph certificates.

No matching optimizer, MILP solver, or producer functions are imported. Vertex
labels in graph6 are 0..9; local graph centers are 0,1 and common vertices use
the shifted labels 2..11. Matching edge masks use graph6 pair order.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

PAIRS = list((a, b) for b in range(1, 10) for a in range(b))


def decode(record):
    assert len(record) == 9 and record[0] == "I"
    bits = "".join(f"{ord(character)-63:06b}" for character in record[1:])
    return {pair for pair, bit in zip(PAIRS, bits) if bit == "1"}


def verify(path):
    seen = set()
    counts = Counter()
    exceptions = []
    for line in Path(path).read_text().splitlines():
        record, removed, first, second = line.split()
        assert record not in seen
        seen.add(record)
        common_edges = decode(record)
        adjacency = [set() for _ in range(10)]
        for a, b in common_edges:
            adjacency[a].add(b)
            adjacency[b].add(a)
        assert max(map(len, adjacency)) <= 4
        zmask, umask, vmask = map(int, (removed, first, second))
        assert 0 <= zmask < 1024 and 0 <= umask < 2**45 and 0 <= vmask < 2**45
        z = {v for v in range(10) if zmask >> v & 1}
        colors = [{edge for bit, edge in enumerate(PAIRS) if mask >> bit & 1}
                  for mask in (umask, vmask)]
        assert not colors[0] & colors[1]
        for matching in colors:
            used_vertices = [v for edge in matching for v in edge]
            assert len(set(used_vertices)) == len(used_vertices)
            assert not set(used_vertices) & z
            assert matching <= common_edges
        residual = {e for e in common_edges if not set(e) & z}
        if common_edges:
            assert z
            assert len(residual) + 2 * len(z) - 1 <= 2 * sum(map(len, colors))
            anchor = min(z) + 2
        else:
            assert not z and not umask and not vmask
            anchor = 2
        packing = [(0, 1, anchor)]
        packing += [(center, a+2, b+2) for center, matching in enumerate(colors)
                    for a, b in matching]
        cover = {(0, 1)} | {(center, v+2) for center in (0, 1) for v in z}
        cover |= {(a+2, b+2) for a, b in residual}
        graph_edges = {(0, 1)} | {(center, v+2) for center in (0, 1) for v in range(10)}
        graph_edges |= {(a+2, b+2) for a, b in common_edges}
        spent = set()
        for triangle in packing:
            boundary = set(combinations(sorted(triangle), 2))
            assert boundary <= graph_edges and not boundary & spent
            spent |= boundary
        assert cover <= graph_edges and len(cover) <= 2 * len(packing)
        assert {e for e in spent if e[0] >= 2} <= cover
        for v in range(2, 12):
            assert {(0, 1), (0, v), (1, v)} & cover
        for a, b in common_edges:
            for center in (0, 1):
                assert {(center, a+2), (center, b+2), (a+2, b+2)} & cover
        counts[f"Z_size_{len(z)}"] += 1
        old = any(all(len(adjacency[a] - {v}) <= 2 for a in range(10) if a != v)
                  for v in range(10))
        counts["lemma46" if old else "beyond_lemma46"] += 1
        if len(z) == 2 and not old:
            exceptions.append(dict(graph6=record,
                                   degrees=sorted(map(len, adjacency)), Z=sorted(z),
                                   first=sorted(colors[0]), second=sorted(colors[1])))
    assert len(seen) == 108376
    return dict(checked_graphs=len(seen), counts=dict(sorted(counts.items())),
                witness_sha256=sha256(Path(path).read_bytes()).hexdigest(),
                two_deleted_vertex_cases=exceptions)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = verify(args.witnesses)
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "two_deleted_vertex_cases"}, indent=2))
