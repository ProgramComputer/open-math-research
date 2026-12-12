"""Independent mixed-topology replay using only the groups and literal tables."""

from itertools import combinations, permutations
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from coordinates import choose_columns, masks
from general import Domain, proof, edge

here = Path(__file__).resolve().parent
cert = (Path(sys.argv[1]) if len(sys.argv) > 1 else here.parent).resolve()
if not __debug__:
    raise RuntimeError("Run the checker with Python assertions enabled")
pairs = list(combinations(range(4), 2))


def representative(m):
    labels = []
    for p in permutations(range(4)):
        labels.append(
            sum(
                1 << pairs.index(edge(p[a], p[b]))
                for j, (a, b) in enumerate(pairs)
                if m >> j & 1
            )
        )
    return min(labels)


expected = {representative(m) for m in range(1, 63)}
assert expected == set(masks(cert))
with TemporaryDirectory() as temp:
    t = Path(temp)
    choose_columns(cert, t)
    for name in ["sites", "wing"]:
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++20",
                "-O3",
                here / f"{name}.cpp",
                "-o",
                t / name,
            ],
            check=True,
        )
    dom = {}
    for s in range(4):
        mode = "strong" if s == 1 else "basic"
        columns = t / f"states-{s}.tsv"
        with (t / "roots.tsv").open("w") as out:
            subprocess.run(
                [t / "sites", mode, str(s), "orbits"], stdout=out, check=True
            )
        with (t / "roots.tsv").open() as src, (t / "cost.tsv").open("w") as out:
            subprocess.run(
                [t / "wing", columns, str(s)], stdin=src, stdout=out, check=True
            )
        dom[s] = Domain(s, columns, t / "cost.tsv", here / f"max-{s}.tsv")
    for m in sorted(expected):
        proof(cert / f"m{m}", m, dom)
