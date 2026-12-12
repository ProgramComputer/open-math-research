"""Rebuild the independent checks for the degree-ten and two residual product certificates."""

import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from canonical import canonical
from prepare import tables

HERE = Path(__file__).resolve().parent
CONFIGS = (
    (
        "degree-ten-lru",
        7,
        False,
        False,
        "30060 nodes, 17209 leaves, 627 protected leaves, 23172 subsets, 0 gap boxes.",
    ),
    (
        "known-seven-gaps",
        8,
        False,
        True,
        "31767 nodes, 17554 leaves, 450 protected leaves, 24823 subsets, 266 gap boxes.",
    ),
    (
        "full-gaps-run",
        8,
        True,
        True,
        "44637 nodes, 22787 leaves, 9939 protected leaves, 40449 subsets, 54 gap boxes.",
    ),
)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "dataset",
        type=Path,
        help="independent-tips folder containing basis.tsv, recursive/ and protected/",
    )
    p.add_argument("--cxx", default="c++")
    a = p.parse_args()
    base = a.dataset.resolve()
    protected = base / "protected"
    with TemporaryDirectory() as temp:
        work = Path(temp)
        for name in ("domain", "prices", "product"):
            subprocess.run(
                [a.cxx, "-O3", "-std=c++20", HERE / (name + ".cpp"), "-o", work / name],
                check=True,
            )
        subprocess.run(
            [work / "domain", protected / "map.bin", protected / "reps.bin"], check=True
        )
        ordinary = work / "ordinary.bin"
        subprocess.run([work / "prices", protected, "0", "31033", ordinary], check=True)
        with subprocess.Popen(
            ["zstd", "-dc", base / "recursive/profiles.bin.zst"], stdout=subprocess.PIPE
        ) as decoded:
            subprocess.run(
                [work / "product", protected, ordinary, "old"],
                stdin=decoded.stdout,
                check=True,
            )
            decoded.stdout.close()
            if decoded.wait() != 0:
                raise RuntimeError("profile decompression failed")
        for folder, outside, full, gaps, expected in CONFIGS:
            rules = work / "rules.txt"
            with rules.open("w") as f:
                for row in tables(base, outside, full):
                    print(*row, file=f)
            folder = protected / folder
            command = [
                work / "product",
                protected,
                ordinary,
                "full" if full else "product",
                folder,
                rules,
                folder / "gap-domains.tsv" if gaps else "-",
            ]
            result = subprocess.run(command, capture_output=True, text=True)
            if result.returncode != 0:
                raise RuntimeError(result.stderr)
            print(result.stdout, end="", flush=True)
            if "Product " + expected not in result.stdout.splitlines():
                raise ValueError("unexpected traversal statistics")
            if gaps:
                canonical(folder)


if __name__ == "__main__":
    main()
