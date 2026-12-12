"""Check product decisions starting from seven-vertex recipes and text certificates."""

import argparse
import gzip
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from canonical import canonical
from prepare import tables
from run import CONFIGS, HERE


def input_text(name, folders, dest):
    for folder in folders:
        if (folder / name).is_file():
            shutil.copyfile(folder / name, dest / name)
            return
        if (folder / (name + ".gz")).is_file():
            with gzip.open(folder / (name + ".gz"), "rb") as src, (dest / name).open("wb") as out:
                shutil.copyfileobj(src, out)
            return
    raise FileNotFoundError(f"Missing {name} in {folders}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("dataset", type=Path, help="directory holding basis.tsv and tree folders")
    p.add_argument("--cxx", default="c++")
    p.add_argument("--degree-ten", action="store_true", help="also check the earlier closed degree-ten tree")
    a = p.parse_args()
    base = a.dataset.resolve()
    aliases = {"known-seven-gaps": "sparse", "full-gaps-run": "saturated"}
    with TemporaryDirectory() as temp:
        work = Path(temp)
        input_text("basis.tsv", [base], work)
        jobs = []
        for folder, outside, full, gaps, expected in CONFIGS:
            if folder == "degree-ten-lru" and not a.degree_ten:
                continue
            dest = work / folder
            dest.mkdir()
            choices = [f / n for f in (base, base / "protected") for n in (aliases.get(folder, folder), folder)]
            for name in ("restrictions.tsv", "decisions.tsv") + (("gap-domains.tsv", "canonical.tsv") if gaps else ()):
                input_text(name, choices, dest)
            jobs.append((dest, outside, full, gaps, expected))
        for name in ("domain", "prices", "product"):
            subprocess.run([a.cxx, "-O3", "-std=c++20", HERE / (name + ".cpp"), "-o", work / name], check=True)
        subprocess.run([work / "domain", work / "map.bin", work / "reps.bin", "--generate"], check=True)
        ordinary = work / "ordinary.bin"
        subprocess.run([work / "prices", work, "0", "31033", ordinary, "--generate"], check=True)
        for dest, outside, full, gaps, expected in jobs:
            rules = work / "rules.txt"
            with rules.open("w") as fp:
                for r in tables(work, outside, full):
                    print(*r, file=fp)
            args = [work / "product", work, ordinary, "full" if full else "product",
                    dest, rules, dest / "gap-domains.tsv" if gaps else "-"]
            res = subprocess.run(args, check=True, stdout=subprocess.PIPE, text=True)
            print(res.stdout, end="", flush=True)
            if "Product " + expected not in res.stdout.splitlines():
                raise ValueError("unexpected product census")
            if gaps:
                canonical(dest)


if __name__ == "__main__":
    main()
