"""Join the independent universal-wing decisions back to the original tight edge."""

import argparse
import json
from collections import Counter
from pathlib import Path

FAMILIES = (83, 84, 85, 86, 87, 88, 89)


def require(truth, message):
    if not truth:
        raise ValueError(message)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("roots", type=Path)
    ap.add_argument("directory", type=Path)
    ap.add_argument(
        "--residual", type=Path, help="write the remaining predecessor pair IDs"
    )
    ap.add_argument("--compare", type=Path, help="check a proposed residual ID list")
    args = ap.parse_args()
    roots = json.loads(args.roots.read_text())
    all_ids = {i for i, _, _ in roots}
    require(len(roots) == len(all_ids) == 16085, "source catalogue size")
    removed = set()
    for k in FAMILIES:
        root_rows = [(i, tuple(r[2:])) for i, n, rs in roots for r in rs if r[0] == k]
        required = {t for i, t in root_rows}
        intersection = set(required)
        for c in (0, 1):
            file = args.directory / f"{k}-{c}.txt"
            rows = [tuple(map(int, l.split())) for l in file.read_text().splitlines()]
            require(
                len(rows) == len(required)
                and all(len(r) == 4 for r in rows)
                and {r[:3] for r in rows} == required,
                "projection decisions missing or duplicated",
            )
            intersection &= {r[:3] for r in rows if r[3] == -1}
        universal = [i for i, t in root_rows if t in intersection]
        print(
            k,
            "occurrences",
            len(root_rows),
            "universal",
            len(universal),
            "distinct reducible pairs",
            len(set(universal)),
        )
        removed.update(universal)
    residual = all_ids - removed
    hist = Counter(n for i, n, rs in roots if i in residual)
    print(
        "excluded",
        len(removed),
        "residual",
        len(residual),
        "saturated pages in the three-vertex part",
        dict(sorted(hist.items())),
    )
    if args.compare:
        require(
            sorted(residual) == json.loads(args.compare.read_text()),
            "proposed residual differs",
        )
    if args.residual:
        args.residual.write_text(json.dumps(sorted(residual)) + "\n")
    require(
        (len(removed), len(residual), hist) == (15899, 186, {2: 14, 3: 172}),
        "aggregate count",
    )


if __name__ == "__main__":
    main()
