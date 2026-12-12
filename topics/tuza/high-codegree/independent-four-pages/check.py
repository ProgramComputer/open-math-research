"""Verify the decision certificate for a triangle with four common neighbors and a tip edge."""

import argparse
from functools import cache
from itertools import combinations, product
from pathlib import Path
import json
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
EDGES = [e for e in combinations(range(7), 2) if e[0] < 3 or e == (3, 4)]
EDGE = {e: 1 << i for i, e in enumerate(EDGES)}
TRIANGLES = [
    sum(EDGE[e] for e in combinations(t, 2))
    for t in combinations(range(7), 3)
    if set(combinations(t, 2)) <= EDGE.keys()
]


def require(ok, explanation):
    if not ok:
        raise ValueError(explanation)


@cache
def can_pack(mask):
    if not mask:
        return True
    first = mask & -mask
    return any(t & first and t & mask == t and can_pack(mask ^ t) for t in TRIANGLES)


def template(rule):
    if rule == ["rim"]:
        # Three central pairs are already K4s through the unique tip edge.
        return 3, [260] * 3
    x, packed = rule
    require(
        0 <= x < 1 << len(EDGE) and 0 <= packed < 1 << len(EDGE) and (x or packed),
        "empty or out-of-range core",
    )
    require(
        can_pack(packed) and not packed & EDGE[3, 4] & ~x,
        "invalid packing or unpaid rim",
    )
    forbidden = 0
    for t in TRIANGLES:
        if not t & x:
            require(not t & packed, "uncovered core triangle touches the packing")
            forbidden |= t
    keys = []
    for c in range(3):

        def mask(edges):
            return sum(1 << j for j in range(4) if edges & EDGE[c, 3 + j])

        keys.append(16 * mask(forbidden | packed) + mask(x))
    return x.bit_count() - 2 * (packed.bit_count() // 3), keys


def decision(data, rules, keys, records):
    width = len(keys)
    require(records and len(records) % width == 0, "incomplete profile file")
    n = len(records) // width
    # Index the site IDs by each coordinate value using little-endian bitsets.
    columns = {}
    for j, k in enumerate(keys):
        indexed = {}
        for i, v in enumerate(records[j::width]):
            if v not in indexed:
                indexed[v] = bytearray((n + 7) // 8)
            indexed[v][i // 8] |= 1 << (i % 8)
        columns[k] = {
            v - 8: int.from_bytes(bits, "little") for v, bits in indexed.items()
        }
    groups = [(1 << n) - 1]
    named = {}
    for i, parent, k, v in data["groups"]:
        require(i == len(groups) and 0 <= parent < i, "invalid group definition")
        child = groups[parent] & columns[k].get(v, 0)
        require(
            child and child != groups[parent] and (parent, k, v) not in named,
            "invalid restriction",
        )
        groups.append(child)
        named[parent, k, v] = i
    nodes = {tuple(r[:3]): r[3:] for r in data["boxes"]}
    require(len(nodes) == len(data["boxes"]), "duplicate decision node")
    checked = set()

    def visit(g):
        if g in checked:
            return
        flag, j = nodes[g]
        cost, k = rules[j]
        values = [
            [v for v, ids in columns[col].items() if ids & groups[i]]
            for col, i in zip(k, g)
        ]
        if flag == "L":
            require(cost + sum(map(max, values)) <= 0, "invalid leaf")
        else:
            require(flag == "S", "unknown decision")
            for picked in product(*values):
                if cost + sum(picked) <= 0:
                    continue
                child = tuple(
                    sorted(
                        parent if len(possible) == 1 else named[parent, col, v]
                        for parent, col, v, possible in zip(g, k, picked, values)
                    )
                )
                require(
                    sum(groups[i].bit_count() for i in child)
                    < sum(groups[i].bit_count() for i in g),
                    "a split failed to reduce its domain",
                )
                visit(child)
        checked.add(g)

    visit((0, 0, 0))
    require(checked == nodes.keys(), "unreached decision nodes")
    print(
        f"{n} projected wing profiles, {len(checked)} checked decisions, {sum(v[0] == 'L' for v in nodes.values())} leaves"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--incidence", type=Path, default=HERE.parents[1] / "book-four-eleven/incidence"
    )
    parser.add_argument("--cxx", default="c++")
    args = parser.parse_args()
    data = json.loads((HERE / "decisions.json").read_text())
    rules = [template(r) for r in data["rules"]]
    keys = sorted({k for _, ks in rules for k in ks})
    require(len(keys) == 43 and len(rules) == 35, "unexpected template set")
    with TemporaryDirectory(prefix="tuza-one-edge-") as work:
        tmp = Path(work)
        (tmp / "keys").write_text(" ".join(map(str, keys)))
        subprocess.run(
            [
                args.cxx,
                "-O3",
                "-std=c++20",
                "-I",
                args.incidence,
                HERE / "wings.cpp",
                "-o",
                tmp / "wings",
            ],
            check=True,
        )
        subprocess.run([tmp / "wings", tmp / "values", tmp / "keys"], check=True)
        decision(data, rules, keys, (tmp / "values").read_bytes())


if __name__ == "__main__":
    main()
