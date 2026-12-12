"""Complete independent replay with the five witness tables as external inputs."""

import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from audit import check
from columns import orbitcols

root = Path(__file__).resolve().parent
cert = (Path(sys.argv[1]) if len(sys.argv) > 1 else root.parent).resolve()
with TemporaryDirectory() as tmp:
    t = Path(tmp)
    for p in ["sites", "wing"]:
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++20",
                root / f"{p}.cpp",
                "-o",
                t / p,
            ],
            check=True,
        )
    expected = orbitcols()
    for line in (cert / "states.tsv").read_text().splitlines():
        i, k = map(int, line.split())
        assert expected[i] == k
    with (t / "sites.tsv").open("w") as f:
        subprocess.run([t / "sites", "basic", "orbits"], stdout=f, check=True)
    with (t / "sites.tsv").open() as src, (t / "prices.tsv").open("w") as out:
        subprocess.run(
            [t / "wing", cert / "states.tsv"], stdin=src, stdout=out, check=True
        )
    check(cert, t / "prices.tsv")
