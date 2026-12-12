"""Replay the whole-theorem check using the existing independent root and wing programs."""

import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from supplement import run

if not __debug__:
    raise RuntimeError("The verifier needs Python assertions.")
here = Path(__file__).resolve().parent
package = (Path(sys.argv[1]) if len(sys.argv) > 1 else here.parent).resolve()
with TemporaryDirectory() as td:
    work = Path(td)
    for name in ("census", "price"):
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++20",
                package / "review-pair" / f"{name}.cpp",
                "-o",
                work / name,
            ],
            check=True,
        )
    for s in (3, 4):
        with (work / "sites.tsv").open("w") as dst:
            subprocess.run([work / "census", str(s)], stdout=dst, check=True)
        with (
            (work / "sites.tsv").open() as src,
            (work / f"prices{s}.tsv").open("w") as dst,
        ):
            subprocess.run([work / "price"], stdin=src, stdout=dst, check=True)
    run(
        package / "templates.json",
        work,
        package.parent / "five-clique-pages" / "classes.jsonl.gz",
    )
