"""Check the five-clique certificates and the complete spiked-edge side census."""
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "four-cycle" / "review"))
from canonical import private_classes


def edges(triangle):
    return set(combinations(triangle, 2))


def check_core(graph, marked, packing, cover):
    triangles = [edges(t) for t in combinations(range(6), 3) if edges(t) <= graph]
    used = set()
    for t in packing:
        e = edges(t)
        if e not in triangles or used & e:
            raise ValueError("invalid core packing")
        used.update(e)
    if not cover <= graph or not used - marked <= cover:
        raise ValueError("spent core edge missing from cover")
    if any(t & marked and not t & cover for t in triangles):
        raise ValueError("uncovered core triangle on a marked edge")
    if len(cover) > 2 * len(packing):
        raise ValueError("positive core deficit")
    return used


def boundary(vertices):
    return sum(1 << (v - 2) for v in vertices if 2 <= v <= 5)


def core_rows():
    clique = set(combinations(range(5), 2))
    check_core(clique, {(0, 1), (0, 2)}, [(0, 1, 2), (0, 3, 4)],
               {(0, 3), (0, 4), (1, 2), (3, 4)})
    graph = clique | {(0, 5), (1, 5)}
    marked = {e for e in graph if e[0] < 2}
    cover = {(0, 1), (2, 3), (2, 4), (3, 4)}
    used = check_core(graph, marked, [(0, 1, 4), (2, 3, 4)], cover)
    pair_states = [16 * boundary(c for c in range(2, 6) if (v, c) in used)
                   + boundary(c for c in range(2, 6) if (v, c) in cover)
                   for v in (0, 1)]
    if pair_states[0] != pair_states[1]:
        raise ValueError("asymmetric core")

    link = sorted(e for e in graph if 0 not in e)
    singles = {}
    for length in range(3):
        for matching in combinations(link, length):
            ends = {v for edge in matching for v in edge}
            if len(ends) != 2 * length:
                continue
            rest = set(link) - set(matching)
            for size in range(6):
                for chosen in combinations(range(1, 6), size):
                    if any(set(chosen).isdisjoint(e) for e in rest):
                        continue
                    state = 16 * boundary(ends) + boundary(chosen)
                    singles[state] = min(singles.get(state, 10), size - length)
    return singles, pair_states[0]


def main():
    singles, state = core_rows()
    graphs = private_classes()
    rows = [(len(graphs), len(singles), state), *sorted(singles.items()), *graphs]
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "spiked-edge"
        subprocess.run(["c++", "-std=c++20", "-O3", str(HERE / "spiked-edge.cpp"),
                        "-o", str(exe)], check=True)
        result = json.loads(subprocess.check_output([str(exe)], input=data, text=True))
    if result != json.loads((HERE / "results.json").read_text()):
        raise ValueError(f"changed census {result}")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
