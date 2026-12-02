"""Independently replay the P4 side census and the published core templates."""
import argparse
from itertools import combinations, product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent.parent / "four-cycle" / "review"))
from canonical import private_classes


def core_rows():
    common = range(2, 6)
    rim = {(2, 3), (3, 4), (4, 5)}
    link = sorted(rim | {(1, c) for c in common})
    index = lambda chosen: sum(1 << (c - 2) for c in common if c in chosen)
    singles = {}
    for mask in range(1 << len(link)):
        used = set()
        matching = []
        for i, edge in enumerate(link):
            if mask >> i & 1:
                used.update(edge)
                matching.append(edge)
        if len(used) != 2 * len(matching):
            continue
        rest = set(link) - set(matching)
        for q in range(32):
            cover = {v + 1 for v in range(5) if q >> v & 1}
            if any(cover.isdisjoint(e) for e in rest):
                continue
            s = 16 * index(used) + index(cover)
            singles[s] = min(singles.get(s, 100), len(cover) - len(matching))
    core = rim | set(product((0, 1), common)) | {(0, 1)}
    ts = {t: set(combinations(t, 2)) for t in combinations(range(6), 3) if set(combinations(t, 2)) <= core}
    pairs = []
    for row in json.loads((ROOT.parent / "core-templates.json").read_text()):
        s = [tuple(t) for t in row["packing"]]
        if any(t not in ts for t in s):
            raise ValueError("packed nontriangle")
        used = set().union(*(ts[t] for t in s))
        cover = set(map(tuple, row["cover"]))
        if (len(used) != 3 * len(s) or not cover <= core
                or any(cover.isdisjoint(edges) for t, edges in ts.items() if min(t) < 2)
                or any(min(e) >= 2 and e not in cover for e in used)):
            raise ValueError("invalid pair certificate")
        states = [16 * index({c for c in common if (v, c) in used})
                  + index({c for c in common if (v, c) in cover}) for v in (0, 1)]
        pairs.append((*states, len(cover) - 2 * len(s)))
    return sorted(singles.items()), pairs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    graphs = private_classes()
    single, pair = core_rows()
    rows = [[len(graphs), len(single), len(pair)], *single, *pair, *graphs]
    data = "".join(" ".join(map(str, r)) + "\n" for r in rows)
    with tempfile.TemporaryDirectory() as temp:
        exe = Path(temp) / "private-cover-check"
        subprocess.run(["c++", "-std=c++20", "-O3", str(ROOT / "check.cpp"), "-o", str(exe)], check=True)
        result = json.loads(subprocess.check_output([str(exe)], input=data, text=True))
    if result["uncovered"] or result["worst_deficit"] > 0 or result["admissible"] == 0:
        raise ValueError(result)
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
