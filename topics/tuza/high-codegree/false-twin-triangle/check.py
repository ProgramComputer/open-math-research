"""Check the two-apex configuration from a raw wing triple and replay the type census."""

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def require(v, reason):
    if not v:
        raise ValueError(reason)


def block(v):
    return 0 if v < 6 else 1 if v < 9 else 2


def link(types, code):
    require(0 <= code < 1 << 21, "invalid cross-edge word")
    a, b, c = types
    require(0 <= a <= b <= 3 and c in (0, 1), "invalid within-part types")
    E = set(combinations(range(3), 2)) | {(block(i), i) for i in range(3, 11)}
    for i, within in enumerate(types):
        vs = range(3 + 3 * i, min(6 + 3 * i, 11))
        E.update(list(combinations(vs, 2))[:within])
    pairs = [e for e in combinations(range(3, 11), 2) if block(e[0]) != block(e[1])]
    E.update(e for i, e in enumerate(pairs) if code >> i & 1)
    return E


def check_literal(record):
    typ = tuple(record["types"])
    code = record["cross"]
    E = link(typ, code) | {(v, a) for v in range(11) for a in (11, 12)}
    P = [tuple(t) for t in record["packing"]]
    X = set(map(tuple, record["selection"]))
    require(
        len(X) == len(record["selection"]) and X <= E,
        "selection contains duplicated or missing edge",
    )
    U = set()
    for t in P:
        require(
            len(t) == len(set(t)) == 3 and t == tuple(sorted(t)), "invalid triangle"
        )
        sides = set(combinations(t, 2))
        require(sides <= E and not sides & U, "invalid packing")
        U.update(sides)
    require(P and len(X) <= 2 * len(P), "nonempty reduction budget")
    require(all(b in (11, 12) for a, b in U - X), "unpaid packed rim")
    for t in combinations(range(13), 3):
        sides = set(combinations(t, 2))
        if sides <= E and sides & U:
            require(sides & X, "affected triangle missed")
    return typ, code


def target():
    # Original centers 0,1,2; four independent common tips 3,4,5,6.
    codes = (33342256, 57658419, 57658419)
    E = set(combinations(range(3), 2)) | {(c, t) for c in range(3) for t in range(3, 7)}
    for c, code in enumerate(codes):
        vs = range(7 + 5 * c, 12 + 5 * c)
        rims = set()
        for i, v in enumerate(vs):
            rims.update((3 + a, v) for a in range(4) if code >> (4 * i + a) & 1)
        rims.update(
            e for j, e in enumerate(combinations(vs, 2)) if code >> (20 + j) & 1
        )
        E.update(rims)
        E.update((c, v) for v in vs if any(v in e for e in rims))
    N = [{b if a == v else a for a, b in E if v in (a, b)} for v in range(22)]
    for x, y, expected in ((3, 4, 1), (5, 6, 0)):
        require(
            N[x] == N[y] and len(N[x]) == 11 and y not in N[x],
            "false twins of degree 11",
        )
        groups = [
            sorted({v for v in N[x] - set(range(3)) if v in N[c]}) for c in range(3)
        ]
        require(
            sorted(map(len, groups)) == [2, 3, 3] and len(set().union(*groups)) == 8,
            "triangle private parts",
        )
        inside = sorted(
            (len(g), sum(e in E for e in combinations(g, 2))) for g in groups
        )
        require(inside == [(2, expected), (3, 0), (3, 0)], "wrong target type")
    print(
        "Both raw tip pairs have the required equal neighborhoods and within-part edge types."
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--target-only",
        action="store_true",
        help="restrict the census to the two types of the original wing triple",
    )
    p.add_argument("--cxx", default="c++")
    a = p.parse_args()
    target()
    expected = {}
    for line in (HERE / "expected.tsv").read_text().splitlines():
        t = line.split()
        expected[tuple(map(int, t[:3]))] = [
            tuple(map(int, c.split("/"))) for c in t[3:]
        ]
    types = {(i, j, c) for i in range(4) for j in range(i, 4) for c in range(2)}
    require(set(expected) == types, "incomplete expected counts")
    if a.target_only:
        types = {(0, 0, 0), (0, 0, 1)}
    records = [
        json.loads(l) for l in (HERE / "literals.jsonl").read_text().splitlines()
    ]
    literal_keys = [check_literal(r) for r in records]
    require(
        len(literal_keys) == len(set(literal_keys)) == 5,
        "literal duplicates or omission",
    )
    wanted = {k for k in literal_keys if k[0] in types}
    found = set()
    total = [[0, 0] for _ in range(6)]
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "link-census"
        subprocess.run(
            [a.cxx, "-O3", "-std=c++20", HERE / "enumerate.cpp", "-o", exe], check=True
        )
        for typ in sorted(types):
            result = subprocess.run(
                [exe, *map(str, typ)], check=True, text=True, capture_output=True
            )
            parts = result.stderr.split()
            require(tuple(map(int, parts[:3])) == typ, "incorrect type header")
            counts = [tuple(map(int, s.split("/"))) for s in parts[3:]]
            require(
                counts == expected[typ] and counts[0][1] == 1 << 21,
                "changed census statistics",
            )
            gaps = [tuple(map(int, s.split())) for s in result.stdout.splitlines()]
            require(
                len(gaps) == counts[5][0] and sum(n for _, n in gaps) == counts[5][1],
                "incomplete residual orbits",
            )
            for code, n in gaps:
                require((typ, code) not in found and n > 0, "invalid residual orbit")
                found.add((typ, code))
            for j, pair in enumerate(counts):
                for i, val in enumerate(pair):
                    total[j][i] += val
            print(
                "type",
                *typ,
                "admissible/single/double/literal orbits",
                *(n for n, _ in counts[2:]),
                flush=True,
            )
    require(
        found == wanted, "residual representatives differ from the checked literals"
    )
    print(
        "Total (orbits, labelled cross-edge words) for admissible, single, double, and literal cases:",
        total[2:],
    )


if __name__ == "__main__":
    main()
