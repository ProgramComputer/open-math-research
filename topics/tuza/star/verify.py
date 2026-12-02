"""Verify the three-center core certificates and the finite private-side bounds."""
import argparse
from itertools import combinations, permutations, product
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "code"))
from diamond_boundary import private_graphs

CENTERS = tuple(range(3))
LEAVES = tuple(range(3, 6))
EDGES = tuple(combinations(CENTERS, 2)) + tuple(product(CENTERS, LEAVES))
TRIANGLES = {t: frozenset(combinations(t, 2)) for t in combinations(range(6), 3)
             if set(combinations(t, 2)) <= set(EDGES)}


def boundary(chosen, center):
    return sum(1 << (t - 3) for t in LEAVES if (center, t) in chosen)


def validate(packing, cover, marked):
    used = [e for t in packing for e in TRIANGLES[t]]
    if len(used) != len(set(used)) or not cover <= set(EDGES):
        raise ValueError("invalid packing or cover on core")
    if any(e not in cover and marked.isdisjoint(e) for e in used):
        raise ValueError("spent core edge outside the marked stars")
    if any(not marked.isdisjoint(t) and cover.isdisjoint(edges) for t, edges in TRIANGLES.items()):
        raise ValueError("uncovered triangle on a marked star")
    return [8 * boundary(used, c) + boundary(cover, c) for c in sorted(marked)]


def singleton_table():
    states = {frozenset(): ()}
    for t, edges in TRIANGLES.items():
        for used, packing in list(states.items()):
            if used.isdisjoint(edges):
                states.setdefault(used | edges, packing + (t,))
    costs = {}
    for mask in range(1 << len(EDGES)):
        cover = {e for i, e in enumerate(EDGES) if mask >> i & 1}
        if any(0 in t and cover.isdisjoint(edge_set) for t, edge_set in TRIANGLES.items()):
            continue
        for used, packing in states.items():
            if any(0 not in e and e not in cover for e in used):
                continue
            index = 8 * boundary(used, 0) + boundary(cover, 0)
            value = len(cover) - 2 * len(packing)
            costs[index] = min(costs.get(index, 100), value)
    return sorted(costs.items())


def expand(templates, marked_size):
    marked = set(range(marked_size))
    costs = {}
    for row in templates:
        for cs in permutations(CENTERS):
            if set(cs[:marked_size]) != marked:
                continue
            for leaves in permutations(LEAVES):
                image = cs + leaves
                packing = [tuple(sorted(image[v] for v in t)) for t in row["packing"]]
                cover = {tuple(sorted(image[v] for v in e)) for e in row["cover"]}
                index = tuple(validate(packing, cover, marked))
                value = len(cover) - 2 * len(packing)
                costs[index] = min(costs.get(index, 100), value)
    return [(*indices, cost) for indices, cost in sorted(costs.items())]


def check_empty_contact():
    deleted = {(0, 1), (0, 2), (1, 2), (0, 3)}
    packing = [(0, 1, 5), (0, 2, 3), (1, 2, 4)]
    cover = {(0, 1), (0, 5), (1, 4), (1, 5), (2, 3), (2, 4)}
    used = [e for t in packing for e in TRIANGLES[t]]
    if (len(used) != len(set(used)) or len(cover) > 2 * len(packing)
            or not set(used) <= cover | deleted
            or any(t & deleted and not t & cover for t in TRIANGLES.values())):
        raise ValueError("invalid certificate for a spoke without an exterior common neighbor")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    check_empty_contact()
    core = json.loads((HERE / "core-families.json").read_text())
    single = singleton_table()
    pairs = expand(core["pair"], 2)
    triples = expand(core["triple"], 3)
    graphs = []
    for n in range(7):
        for edges in private_graphs(n):
            adjacency = [0] * n
            for a, b in edges:
                adjacency[a] |= 1 << b
                adjacency[b] |= 1 << a
            if all(row.bit_count() <= 4 for row in adjacency):
                graphs.append([n, *adjacency])
    rows = [[len(single), len(pairs), len(triples), len(graphs)], *single, *pairs, *triples, *graphs]
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "star-check"
        subprocess.run([*shlex.split(os.environ.get("CXX", "c++")), "-std=c++20", "-O2",
                        str(HERE / "side-profiles.cpp"), "-o", str(binary)], check=True)
        run = subprocess.run([str(binary)], input=data, text=True, capture_output=True, check=True)
    result = json.loads(run.stdout)
    if result["uncovered_triples"] or not result["side_patterns"]:
        raise ValueError("incomplete side coverage")
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
