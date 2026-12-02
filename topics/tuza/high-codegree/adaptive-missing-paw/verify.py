"""Replay the local recipes, domination, and covering boxes for the missing paw."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REVIEW = HERE / "review"
CARDS = HERE / "certificates"
sys.path.insert(0, str(REVIEW))

from site_domain import replay
from tree import check


def solve(compiler):
    retained, domain = replay(CARDS / "positive-hints.json")
    print(f"Checked {domain['positive_singletons']:,} singleton reductions", file=sys.stderr, flush=True)
    with TemporaryDirectory(prefix="tuza-missing-paw-") as directory:
        scratch = Path(directory)
        for source in ("local", "domination"):
            subprocess.run([compiler, "-std=c++20", "-O3", str(REVIEW / (source + ".cpp")),
                            "-o", str(scratch / source)], check=True)
        prices = scratch / "prices.txt"
        words = "".join(" ".join(map(str, row)) + "\n" for row in retained)
        with prices.open("w") as output:
            local = subprocess.run([str(scratch / "local"), "--generate"], input=words,
                                   text=True, stdout=output, stderr=subprocess.PIPE, check=True)
        counts = tuple(map(int, local.stderr.split()))
        if counts[:3] != (len(retained), 0, len(retained) * 256) or counts[3] + counts[4] != counts[2]:
            raise ValueError("local recipe count mismatch")
        with prices.open() as stream:
            keys = [tuple(map(int, line.split(maxsplit=6)[:6])) for line in stream]
        if keys != [(*row, 0) for row in retained]:
            raise ValueError("generated price rows must align with every retained site")
        print(f"Checked {counts[2]:,} expanded local recipes", file=sys.stderr, flush=True)
        output = subprocess.check_output([str(scratch / "domination"), str(prices),
                                          str(CARDS / "maximal-sites.txt")], text=True)
        domination = tuple(map(int, output.split()))
        if len(domination) != 9 or domination[:4] != (37_754, 2, 5_898, 75_508):
            raise ValueError("domination domain mismatch")
        if domination[6] != domination[3] * 256:
            raise ValueError("domination coordinate count mismatch")
        boxes = check(prices, CARDS)
    return {
        "domain": domain,
        "local_recipes": dict(zip(
            ("sites", "discarded", "checked", "full_star", "partial_star",
             "special_triangle_recipes", "comparisons_changed", "multi_parent_checks"), counts)),
        "domination": dict(zip(
            ("sites", "tip_group_order", "bounding_rows", "oriented_sites",
             "distinct_profiles", "searched_witnesses", "coordinate_checks",
             "witness_checksum", "stored_witnesses"), domination)),
        "adaptive_boxes": boxes,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cxx", default="c++")
    parser.add_argument("--record", type=Path)
    args = parser.parse_args()
    result = json.dumps(solve(args.cxx), indent=2) + "\n"
    if args.record:
        args.record.write_text(result)
    print(result, end="")


if __name__ == "__main__":
    main()
