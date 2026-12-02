"""Check core certificates, generate private graph representatives, and replay the side census."""

import argparse
import itertools
import json
import os
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "code"))
from diamond_boundary import private_graphs

COMMON = range(2, 6)
CYCLE = {(2, 3), (3, 4), (4, 5), (2, 5)}


def boundary(vertices):
    return sum(1 << (c - 2) for c in COMMON if c in vertices)


def single_core():
    link = CYCLE | {(1, c) for c in COMMON}
    costs = {}
    for size in range(3):
        for matching in itertools.combinations(link, size):
            spent = [v for e in matching for v in e]
            if len(set(spent)) != 2 * size:
                continue
            for qsize in range(6):
                for cover in itertools.combinations(range(1, 6), qsize):
                    if any(set(cover).isdisjoint(e) for e in link.difference(matching)):
                        continue
                    state = 16 * boundary(spent) + boundary(cover)
                    costs[state] = min(costs.get(state, 10), qsize - size)
    return sorted(costs.items())


def pair_cores():
    core = CYCLE | {(0, 1)} | set(itertools.product((0, 1), COMMON))
    triangles = [set(itertools.combinations(t, 2)) for t in itertools.combinations(range(6), 3)
                 if min(t) < 2 and set(itertools.combinations(t, 2)) <= core]
    result = []
    for t in json.loads((HERE / "core-packings.json").read_text()):
        packing = t["packing"]
        cover = set(map(tuple, t["cover"]))
        used = [e for tri in packing for e in itertools.combinations(tri, 2)]
        if (any(len(tri) != 3 or list(sorted(set(tri))) != tri for tri in packing)
                or len(used) != len(set(used)) or not set(used) <= core
                or not cover <= core or any(e not in cover for e in used if min(e) >= 2)
                or any(triangle.isdisjoint(cover) for triangle in triangles)):
            raise ValueError("invalid core packing or cover")
        states = [16 * boundary({c for c in COMMON if (v, c) in used})
                  + boundary({c for c in COMMON if (v, c) in cover}) for v in (0, 1)]
        result.append((*states, len(cover) - 2 * len(packing)))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    singles, pairs = single_core(), pair_cores()
    graphs = []
    for n in range(7):
        for edges in private_graphs(n):
            adj = [0] * n
            for a, b in edges:
                adj[a] |= 1 << b
                adj[b] |= 1 << a
            if all(row.bit_count() <= 4 for row in adj):
                graphs.append([n, *adj])
    rows = [[len(singles), len(pairs), len(graphs)], *singles, *pairs, *graphs]
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "side-profiles"
        subprocess.run([*shlex.split(os.environ.get("CXX", "c++")), "-std=c++20", "-O2",
                        str(HERE / "side-profiles.cpp"), "-o", str(binary)], check=True)
        run = subprocess.run([str(binary)], input=data, text=True, capture_output=True, check=True)
    report = json.loads(run.stdout)
    if report["uncovered_ordered_pairs"] or not report["frontier"]:
        raise ValueError("incomplete coverage")
    text = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
