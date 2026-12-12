"""Run the full independent seven-family audit and export the 186 surviving pair IDs."""

import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--high", type=Path, required=True)
    p.add_argument("--survivors", type=Path, required=True)
    p.add_argument("--residual", type=Path, help="write the remaining pair IDs")
    p.add_argument("--compare", type=Path, help="compare a supplied residual ID list")
    a = p.parse_args()
    with TemporaryDirectory() as scratch:
        data = Path(scratch) / "rooted.json"

        def run(name, *args):
            subprocess.run([sys.executable, "-B", HERE / name, *args], check=True)

        run(
            "roots.py",
            "--high",
            a.high.resolve(),
            "--survivors",
            a.survivors.resolve(),
            data,
        )
        run("run.py", data, scratch)
        flags = []
        if a.residual:
            flags.extend(["--residual", a.residual.resolve()])
        if a.compare:
            flags.extend(["--compare", a.compare.resolve()])
        run("summarize.py", data, scratch, *flags)


if __name__ == "__main__":
    main()
