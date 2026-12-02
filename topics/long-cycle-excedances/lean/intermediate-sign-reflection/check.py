"""Check actual original gap signs on the pinned Lean and mathlib stack."""
import argparse
import json
from pathlib import Path
import runpy
from time import perf_counter

HERE = Path(__file__).resolve().parent
ENDPOINT = runpy.run_path(str(HERE.parent / "packed-endpoints/check.py"))
AUDIT = ENDPOINT["COMPACT"]["audit_module"]
GENERATE = runpy.run_path(str(HERE / "generate.py"))
FAST = HERE.parent / "fast-packed-checks"
LEDGER = HERE.parents[1] / "intermediate/witness-ledger"


def check(project, imports, cutoff, width, block):
    ENDPOINT["check"](project, imports)
    plan = (
        (FAST, "CoarseTail", ["coarse_geometric_tail"]),
        (FAST, "CoarseCheck", ["packed_check_of_coarse"]),
        (FAST, "FastPackedPoint", ["fastCoarseCheck_eq"]),
        (FAST, "RepositoryFastPackedPoint", ["original_signed_of_fast_packed_words"]),
        (FAST, "RowWordStorage", ["unpackWordRow_packWordRow"]),
        (HERE.parent / "packed-shard", "PackedRowCore", ["wordOK_sound"]),
        (LEDGER, "WitnessLedger", ["check_sound"]),
        (HERE, "PackedRowsParameterized", ["packedRows_sound", "length_unpackWordRow"]),
        (HERE, "RepositoryLedgerGapSigns", ["original_ledger_gap_of_check"]),
    )
    generated = project / f"generated-ledger-{cutoff}"
    GENERATE["write"](generated, cutoff, width, block)
    for folder, name, axioms in (*plan, *(
        (generated, name, axioms)
        for name, axioms in json.loads((generated / "plan.json").read_text())
    )):
        start = perf_counter()
        AUDIT(project, name, set(axioms), folder / (name + ".lean"))
        obj = project / ".lake/build/lib/lean" / (name + ".olean")
        print(f"LedgerCheck {name} seconds={perf_counter()-start:.3f} "
              f"olean_bytes={obj.stat().st_size}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("imports", type=Path, nargs="?")
    parser.add_argument("--cutoff", type=int, default=13)
    parser.add_argument("--width", type=int, default=60)
    parser.add_argument("--block", type=int, default=12)
    args = parser.parse_args()
    check(args.project.resolve(), args.imports.resolve() if args.imports else None,
          args.cutoff, args.width, args.block)
