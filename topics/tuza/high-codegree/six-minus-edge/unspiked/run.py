"""Build and run the independent zero-spike verification, using temporary tables."""

import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    here = Path(__file__).resolve().parent
    with TemporaryDirectory() as temp:
        scratch = Path(temp)
        for name in ("roots", "prices"):
            subprocess.run(
                [
                    "c++",
                    "-std=c++20",
                    "-O3",
                    str(here / (name + ".cpp")),
                    "-o",
                    str(scratch / name),
                ],
                check=True,
            )
        roots = scratch / "roots.tsv"
        rows = scratch / "rows.tsv"
        with roots.open("w") as f:
            subprocess.run([scratch / "roots"], stdout=f, check=True)
        with roots.open() as src, rows.open("w") as dst:
            subprocess.run([scratch / "prices"], stdin=src, stdout=dst, check=True)
        subprocess.run([sys.executable, "-B", here / "product.py", rows], check=True)
        subprocess.run([sys.executable, "-B", here / "completion.py"], check=True)


if __name__ == "__main__":
    main()
