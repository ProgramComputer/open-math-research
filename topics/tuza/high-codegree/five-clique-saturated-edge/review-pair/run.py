"""Build and replay the independent pair-only page check from its 13 literals."""

import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from product import run

if not __debug__:
    raise RuntimeError("The verifier requires Python assertions.")
d = Path(__file__).resolve().parent
with TemporaryDirectory() as td:
    work = Path(td)
    for src in ["census", "price"]:
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++20",
                d / f"{src}.cpp",
                "-o",
                work / src,
            ],
            check=True,
        )
    for arity in (3, 4):
        with (work / "domain.tsv").open("w") as out:
            subprocess.run([work / "census", str(arity)], stdout=out, check=True)
        with (
            (work / "domain.tsv").open() as domain,
            (work / f"prices{arity}.tsv").open("w") as out,
        ):
            subprocess.run([work / "price"], stdin=domain, stdout=out, check=True)
    run(d / "literals.tsv", work)
