"""Check every remaining endpoint pair by using a common neighbor in the part of size three."""

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from geometry import build

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--survivors", type=Path, required=True)
    parser.add_argument("--residual", type=Path, required=True)
    parser.add_argument("--cxx", default="c++")
    args = parser.parse_args()
    original = json.loads(args.survivors.read_text())
    remaining = json.loads(args.residual.read_text())
    if len(original) != 100119 or len(set(remaining)) != 186 or len(remaining) != 186:
        raise ValueError("Unexpected predecessor domain")
    with TemporaryDirectory(prefix="tuza-five-clique-count-") as scratch:
        tmp = Path(scratch)
        cases = build(original, remaining, tmp)
        for name in ("core", "pivots"):
            subprocess.run(
                [args.cxx, "-O3", "-std=c++20", HERE / f"{name}.cpp", "-o", tmp / name],
                check=True,
            )
        menus = tmp / "menus.bin"
        mapping = tmp / "mapping.txt"
        with mapping.open("w") as out:
            subprocess.run(
                [tmp / "core", tmp / "cores.txt", tmp / "cases.txt", menus],
                check=True,
                stdout=out,
            )
        originals = {(i, z, c): (shape, a, b) for i, z, c, shape, a, b in cases}
        numbered = {}
        shapes = {}
        for line in mapping.read_text().splitlines():
            i, z, c, number, shape = map(int, line.split())
            key = i, z, c
            if key not in originals or shape != originals[key][0] or key in numbered:
                raise ValueError(
                    "Incorrect map from original occurrence to transfer table"
                )
            if shapes.setdefault(number, originals[key]) != originals[key]:
                raise ValueError("Different endpoint conditions use the same table")
            numbered[key] = number
        if (
            len(originals) != 8676
            or set(numbered) != set(originals)
            or set(shapes) != set(range(8116))
        ):
            raise ValueError("Incomplete transfer tables")
        if menus.stat().st_size != 4096 * len(shapes):
            raise ValueError("Truncated transfer tables")
        output = subprocess.run(
            [tmp / "pivots", menus, mapping, tmp / "cores.txt"],
            check=True,
            text=True,
            capture_output=True,
        )
        print(output.stderr, end="")
        results = [tuple(map(int, s.split())) for s in output.stdout.splitlines()]
        if results != [(i, -1) for i in range(len(shapes))]:
            raise ValueError(
                "An endpoint condition still admits a pivot without a reduction"
            )
        print(
            "All 544 saturated rooted sites pass across all 186 residual endpoint pairs."
        )


if __name__ == "__main__":
    main()
