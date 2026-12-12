"""Regenerate the tight-edge catalogue and replay both finite reductions."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
HIGH = HERE.parent


def regenerate(destination):
    matching = HIGH / "tight-edge-matching"
    sys.path.insert(0, str(matching / "review"))
    sys.path.insert(0, str(HIGH / "missing-fork"))
    from catalogue import MISSING, check
    from replay import compare_sites

    with TemporaryDirectory() as work:
        tmp = Path(work)
        _, _, exceptions = compare_sites(
            "c++",
            tmp,
            "k23",
            sorted(MISSING),
            matching / "certificates/core-templates.txt.gz",
        )

        def save(rows):
            destination.write_text(json.dumps(rows, separators=(",", ":")) + "\n")

        check(tmp / "sites.txt", exceptions, None, inspect_survivors=save)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--survivors", type=Path, help="reuse the verified 100,119-pair catalogue"
    )
    parser.add_argument(
        "--save-catalogue", type=Path, help="retain the catalogue when regenerating it"
    )
    args = parser.parse_args()
    with TemporaryDirectory() as work:
        tmp = Path(work)
        source = args.survivors
        if source is None:
            source = args.save_catalogue or tmp / "catalogue.json"
            regenerate(source)
        elif args.save_catalogue:
            parser.error("--save-catalogue applies when regenerating the catalogue")
        residual = tmp / "residual.json"
        subprocess.run(
            [
                sys.executable,
                "-B",
                HERE / "first-stage/check.py",
                "--high",
                HIGH,
                "--survivors",
                source,
                "--compare",
                HERE / "first-stage/remaining.json",
                "--residual",
                residual,
            ],
            check=True,
        )
        subprocess.run(
            [
                sys.executable,
                "-B",
                HERE / "second-stage/check.py",
                "--survivors",
                source,
                "--residual",
                residual,
            ],
            check=True,
        )


if __name__ == "__main__":
    main()
