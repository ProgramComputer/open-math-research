#!/usr/bin/env python3
"""Generate untrusted integer-jet checkpoints for the marked transfer."""

from argparse import ArgumentParser
from collections import defaultdict
import json
from pathlib import Path
import re


ORDINARY = ["empty", "single", "separate", "joined"]
MARKED = ["markedIdle", "markedActive", "markedJoined", "markedSeparate"]
KINDS = ORDINARY + MARKED + ORDINARY
ZERO = (0, 0, 0)
ONE = (1, 0, 0)
START = {0: [(0, 0)], 3: [(0, 0)], 4: [(0, 0)] * 2, 6: [(1, 0)], 7: [(0, 0)]}
FINISH = {4: [0], 5: [1], 6: [0], 8: [0], 9: [1], 10: [2], 11: [1]}


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(c, a):
    return tuple(c * x for x in a)


def mul_x(a, b, q):
    return (a*q[0], b*q[0]+a*q[1], 2*b*q[1]+a*q[2])


def monomial(a, b, exponent, q):
    for _ in range(exponent):
        q = mul_x(a, b, q)
    return scale(b ** (2-exponent), q)


def load_table(path):
    text = path.read_text().split("def table : Kind", 1)[1].split("def initialTable", 1)[0]
    table = defaultdict(list)
    for line in text.splitlines():
        m = re.match(r"\s*\| \.(\w+), \.(\w+) => \[(.*?)\]$", line)
        if m:
            table[m[1], m[2]] = [tuple(map(int, pair))
                                  for pair in re.findall(r"\((\d+),(\d+)\)", m[3])]
    assert len(table) == 52
    return table


def tables(a, b, upper, last, weights):
    allowed = {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)}
    sources = [[] for _ in range(12)]
    for j, dst in enumerate(KINDS):
        for i, src in enumerate(KINDS):
            if (i//4, j//4) in allowed:
                sources[j] += [(i, 3-d, e) for d, e in weights[src, dst]]
    table = [[ZERO]*(upper+1) for _ in KINDS]
    for i, terms in START.items():
        for d, e in terms:
            d = 1-d
            if d > upper:
                continue
            table[i][d] = plus(table[i][d], monomial(a, b, e, ONE))
    free = [monomial(a, b, e, ONE) for e in (0, 1, 2, 1)]
    yield 0, table, free
    for n in range(1, last+1):
        nxt = [[ZERO]*(upper+1) for _ in KINDS]
        for j, moves in enumerate(sources):
            for i, d, e in moves:
                for k in range(d, min(upper, 3*n+1)+1):
                    q = table[i][k-d]
                    if q != ZERO:
                        nxt[j][k] = plus(nxt[j][k], monomial(a, b, e, q))
        table = nxt
        free = [jet_sum(monomial(a, b, e, free[j])
                        for j, dst in enumerate(ORDINARY) for _, e in weights[src, dst])
                for src in ORDINARY]
        yield n, table, free


def jet_sum(items):
    out = ZERO
    for item in items:
        out = plus(out, item)
    return out


def laguerre(a, b, cap, n, table, free):
    domain = range(3*n+1-cap)
    marked = jet_sum(monomial(a, b, e, table[j][k])
                     for k in domain for j, exponents in FINISH.items()
                     for e in exponents)
    weighted_mark = mul_x(a, b, marked)
    v, d, dd = plus(scale(b**3, plus(free[0], free[3])), scale(-1, weighted_mark))
    return d*d-v*dd


def packed_row(row):
    return ";".join(",".join(map(str, jet)) for jet in row)


def write_module(output, name, lines):
    (output / f"{name}.lean").write_text("\n".join([*lines, ""]))


def module_names(shard, rows):
    last = max(row["length"] - 1 for row in rows)
    return [f"{shard}C{n//10:02d}" for n in range(0, last+1, 10)]


def write_shard(output, shard, rows, weights):
    a, b = rows[0]["a"], rows[0]["b"]
    bound = max(3*(row["length"]-1)-row["cap"] for row in rows)
    last = max(row["length"]-1 for row in rows)
    names = module_names(shard, rows)
    namespace = f"LadderMark.Finite.{shard}"
    by_column = defaultdict(list)
    for witness in rows:
        by_column[witness["length"]-1].append(witness)
    lines = []
    for n, marked, free in tables(a, b, bound, last, weights):
        chunk = n // 10
        if n % 10 == 0:
            if n:
                write_module(output, names[chunk-1], lines + [f"end {namespace}"])
            imports = ["import JetLiterals", "import GapBridge"] if not n else [f"import {names[chunk-1]}"]
            lines = imports + [
                "", f"namespace {namespace}", "", "set_option maxHeartbeats 0",
                "set_option maxRecDepth 200000", "",
            ]
            if not n:
                lines += [
                    f"abbrev numerator : ℤ := {a}",
                    f"abbrev denominator : ℤ := {b}",
                    f"abbrev bound : ℕ := {bound}",
                    "def step := advanceDJFast numerator denominator bound",
                    "def unmarkedStep := freeAdvanceJ numerator denominator", "",
                ]
        marked_expr = f"step marked{n-1}" if n else "initialDJ numerator denominator bound"
        free_expr = f"unmarkedStep unmarked{n-1}" if n else "freeInitialJ numerator denominator"
        marked_predecessor = f", marked{n-1}_correct" if n else ""
        free_predecessor = f", unmarked{n-1}_correct" if n else ""
        transfer_step = "  simp only [step, advanceDJFast_eq]; rfl" if n else "  rfl"
        lines += [
            f'def marked{n} : JetTable := jetTable% "{"|".join(map(packed_row, marked))}"',
            f'def unmarked{n} : List Jet := jetRow% "{packed_row(free)}"',
            f"private theorem marked{n}_step : marked{n} = {marked_expr} := by decide +kernel",
            f"private theorem unmarked{n}_step : unmarked{n} = {free_expr} := by decide +kernel",
            f"theorem marked{n}_correct : marked{n} = tableDJ numerator denominator bound {n} := by",
            f"  rw [marked{n}_step{marked_predecessor}]", transfer_step,
            f"theorem unmarked{n}_correct : unmarked{n} = freeTableJ numerator denominator {n} := by",
            f"  rw [unmarked{n}_step{free_predecessor}]", "  rfl", "",
        ]
        for witness in by_column[n]:
            cap = witness["cap"]
            expected = int(witness["laguerre"]) * b**(2*n+10)
            actual = laguerre(a, b, cap, n, marked, free)
            if actual != expected or actual >= 0:
                raise ValueError(f"Invalid Laguerre witness for cap {cap}")
            lines += [
                f"private theorem sign_{cap} :",
                f"    jlaguerre (finishCappedDJ numerator denominator {cap} {n} marked{n} unmarked{n}) < 0 := by",
                "  decide +kernel", "",
                f"theorem graph_witness_{cap} : ¬ (Six.poly {cap} {n+1}).Splits := by",
                f"  rw [← cappedTransfer_eq_original {cap} {n} (by decide)]",
                f"  apply cappedTransfer_nonsplit_of_defCheck numerator denominator (by decide) bound {cap} {n} (by decide)",
                f"  change jlaguerre (finishCappedDJ numerator denominator {cap} {n}",
                f"    (tableDJ numerator denominator bound {n}) (freeTableJ numerator denominator {n})) < 0",
                f"  rw [← marked{n}_correct, ← unmarked{n}_correct]",
                f"  exact sign_{cap}",
                f"#print axioms graph_witness_{cap}", "",
            ]
    write_module(output, names[-1], lines + [f"end {namespace}"])
    (output / f"{shard}.modules").write_text("\n".join(names) + "\n")


def write_endpoint(output, shards):
    names = ["CapSixWitness", "SevenEightWitness"]
    witnesses = {
        6: (89, "Six.cap_six_graph_witness"),
        7: (8, "Six.CapsSevenEight.Cap7.graph_witness"),
        8: (7, "Six.CapsSevenEight.Cap8.graph_witness"),
    }
    for shard, rows in shards.items():
        names.append(module_names(shard, rows)[-1])
        for row in rows:
            cap = row["cap"]
            witnesses[cap] = (row["length"], f"{shard}.graph_witness_{cap}")
    lines = [f"import {name}" for name in names]
    lines += [
        "import Mathlib.Tactic.IntervalCases", "",
        "namespace LadderMark.Finite", "", "open Polynomial", "",
        "set_option maxRecDepth 200000 in", "set_option maxHeartbeats 0 in",
        "/-- For each indicated cap there is a positive ladder length whose original",
        "packing polynomial does not split into real linear factors. -/",
        "theorem finite_graph_witness_range (s : ℕ) (hlo : 6 ≤ s) (hhi : s ≤ 265) :",
        "    ∃ n : ℕ, 0 < n ∧ ¬ (Six.poly s n).Splits := by",
        "  interval_cases s",
    ]
    for n, proof in (witnesses[cap] for cap in range(6, 266)):
        lines.append(f"  · exact ⟨{n}, by decide, {proof}⟩")
    lines += ["", "#print axioms finite_graph_witness_range", "", "end LadderMark.Finite"]
    write_module(output, "FiniteGraphRange", lines)


def load_witnesses(certificates):
    points = defaultdict(list)
    seen = set()
    for path in certificates:
        for row in json.loads(path.read_text()):
            a, b, cap, n = (row["a"], row["b"], row["cap"], row["length"]-1)
            if cap in seen or not (a < 0 < b and 0 <= 3*n-cap and 3*n+1 < 2*(cap+1)):
                raise ValueError(f"Invalid or duplicate cap {cap} in {path}")
            seen.add(cap)
            points[a, b].append(row)
    if seen != set(range(9, 266)):
        raise ValueError("Certificates must cover exactly caps 9 through 265")
    return {f"FiniteAbs{-a}Den{b}": rows for (a, b), rows in sorted(points.items())}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("certificates", type=Path, nargs="+")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--matrix", action="store_true")
    mode.add_argument("--endpoint", action="store_true")
    mode.add_argument("--shard")
    args = parser.parse_args()
    shards = load_witnesses(args.certificates)
    if args.matrix:
        print(json.dumps(list(shards)))
        return
    args.output.mkdir(parents=True, exist_ok=True)
    if not args.shard:
        write_endpoint(args.output, shards)
    if not args.endpoint:
        weights = load_table(args.output / "MarkedLocal.lean")
        selected = [args.shard] if args.shard else shards
        for shard in selected:
            write_shard(args.output, shard, shards[shard], weights)


if __name__ == "__main__":
    main()
