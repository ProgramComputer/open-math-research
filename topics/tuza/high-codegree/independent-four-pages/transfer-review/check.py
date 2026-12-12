"""Check 28 literal joint reductions directly on their three complete center links."""

import argparse
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
CORE = tuple(e for e in combinations(range(7), 2) if e[0] < 3 or e == (3, 4))


def require(truth, reason):
    if not truth:
        raise ValueError(reason)


def graph(codes):
    require(
        len(codes) == 3 and all(type(v) is int and 0 <= v < 1 << 30 for v in codes),
        "invalid wing code",
    )
    edges = set(CORE)
    for center, code in enumerate(codes):
        private = range(7 + 5 * center, 12 + 5 * center)
        rims = set()
        for i, v in enumerate(private):
            for j in range(4):
                if code & (1 << (4 * i + j)):
                    rims.add((3 + j, v))
        for j, t in enumerate(combinations(private, 2)):
            if code & (1 << (20 + j)):
                rims.add(t)
        edges.update(rims)
        # A zero-degree private slot means that this vertex is absent.
        for v in private:
            if any(v in rim for rim in rims):
                edges.add((center, v))
    return edges


def decode_core(mask):
    require(type(mask) is int and 0 <= mask < 1 << len(CORE), "invalid core mask")
    return {edge for i, edge in enumerate(CORE) if mask & (1 << i)}


def simplices(items, size):
    result = []
    for item in items:
        require(
            len(item) == size and all(type(v) is int and 0 <= v < 22 for v in item),
            "invalid vertex labels",
        )
        require(list(sorted(set(item))) == item, "vertex labels must be increasing")
        result.append(tuple(item))
    require(len(result) == len(set(result)), "duplicate simplex")
    return result


def verify(w):
    require(
        len(w["leaf"]) == 3 and all(type(i) is int and i >= 0 for i in w["leaf"]),
        "invalid leaf key",
    )
    E = graph(w["wings"])
    X0, U0 = map(decode_core, w["core"])
    require(X0 or U0, "empty literal core recipe")
    P = simplices(w["packing"], 3)
    X = set(simplices(w["selection"], 2))
    require(P and X0 <= X <= E, "empty packing or unavailable selected edge")
    U = set()
    pcore = set()
    wing_centered = []
    outer = 0
    for t in P:
        sides = set(combinations(t, 2))
        require(
            sides <= E and U.isdisjoint(sides),
            "triangle unavailable or packing reuses an edge",
        )
        U.update(sides)
        if t[-1] < 7:
            pcore.update(sides)
        elif t[0] < 3:
            wing_centered.extend((e for e in sides if e in CORE))
        else:
            outer += 1
    require(pcore == U0, "core packed-edge mask differs from the packing")
    require(
        U0 <= X0 | {e for e in CORE if e[0] < 3},
        "core recipe leaves an outer rim unpaid",
    )
    require(len(X) <= 2 * len(P), "selection exceeds packing budget")
    require(
        all(e[0] < 3 for e in U - X),
        "unpaid packed edge outside the three complete stars",
    )
    missed_core = set()
    affected = 0
    for t in combinations(range(22), 3):
        sides = set(combinations(t, 2))
        if not sides <= E:
            continue
        if t[-1] < 7 and sides.isdisjoint(X0):
            missed_core.update(sides)
        if sides & U:
            require(sides & X, "triangle on a packed edge misses the selection")
            affected += 1
    require(
        not missed_core & U0 and not (missed_core | U0).intersection(wing_centered),
        "core recipe blocks a packed spoke",
    )
    return outer, affected


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--witnesses", type=Path, default=HERE / "leaf-witnesses.jsonl")
    ap.add_argument(
        "--decisions",
        type=Path,
        help="also compare the leaf keys and literal core masks with the product certificate",
    )
    args = ap.parse_args()
    records = [json.loads(line) for line in args.witnesses.read_text().splitlines()]
    leaves = {}
    outside = 0
    affected = 0
    for row in records:
        try:
            outer, count = verify(row)
        except ValueError as exc:
            raise ValueError(f"leaf {row.get('leaf')}: {exc}") from exc
        key = tuple(row["leaf"])
        require(key not in leaves, "duplicate leaf")
        leaves[key] = row["core"]
        outside += int(outer > 0)
        affected += count
    require(len(leaves) == 28, "expected 28 distinct literal leaves")
    if args.decisions:
        d = json.loads(args.decisions.read_text())
        expected = {
            tuple(row[:3]): d["rules"][row[4]]
            for row in d["boxes"]
            if row[3] == "L" and d["rules"][row[4]] != ["rim"]
        }
        require(
            leaves == expected,
            "leaf keys or literal core masks differ from the decision certificate",
        )
        print("All leaf keys and core masks agree with the product certificate.")
    print(
        f"{len(leaves)} ambient-safe packing and cover witnesses passed. Checked {affected} affected triangles. {outside} examples use an outer triangle."
    )


if __name__ == "__main__":
    main()
