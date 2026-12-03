"""Check actual original gap signs on the pinned Lean and mathlib stack."""
import argparse
import json
from pathlib import Path
import runpy
from time import perf_counter

HERE = Path(__file__).resolve().parent
TOPIC = HERE.parent
COMPACT = runpy.run_path(str(TOPIC / "compact-rows/check.py"))
CLOSURE = runpy.run_path(str(TOPIC / "angular-interlacing/check.py"))
AUDIT = COMPACT["audit_module"]
GENERATE = runpy.run_path(str(HERE / "generate.py"))
NEW = {"PackedRowsParameterized", "RepositoryLedgerGapSigns"}
FINAL = "RepositoryQuotientAudit.original_ledger_gap_of_check"
SOURCE_DIRS = (*CLOSURE["SOURCE_DIRS"], HERE, TOPIC / "compact-rows",
               TOPIC / "packed-shard", TOPIC / "fast-insertion",
               TOPIC / "packed-endpoints", TOPIC / "fast-packed-checks",
               TOPIC.parent / "intermediate/witness-ledger")


def proof_plan(new):
    ordered = {}
    frozen = set()
    for root in sorted(new):
        modules, upstream = CLOSURE["plan"](root, {root}, SOURCE_DIRS)
        ordered.update(modules)
        frozen.update(upstream)
    return ordered, frozen


def prepare(project, imports, adaptive, packed_recurrence):
    new = NEW | {"AdaptiveLedgerPrefix"} if adaptive else NEW
    if packed_recurrence:
        new = new | {"PackedConvolutionSound", "PackedRecurrenceCheck"}
    final = "RepositoryQuotientAudit.original_ledger_gap_of_prefix_check" if adaptive else FINAL
    ordered, frozen = proof_plan(new)
    CLOSURE["start"](project, imports, COMPACT["COMMON"])
    CLOSURE["compile_closure"](project, ordered, frozen, new=new, final=final, strict=True)


def audit_generated(project, generated):
    for name, axioms in json.loads((generated / "plan.json").read_text()):
        start = perf_counter()
        AUDIT(project, name, set(axioms), generated / (name + ".lean"))
        obj = project / ".lake/build/lib/lean" / (name + ".olean")
        print(f"LedgerCheck {name} seconds={perf_counter()-start:.3f} "
              f"olean_bytes={obj.stat().st_size}", flush=True)


def check(project, imports, cutoff, width, block, adaptive=False, gap_block=0,
          packed_recurrence=False, *, generate_modules=None, additional_modules=()):
    prepare(project, imports, adaptive, packed_recurrence)
    for source, declarations in additional_modules:
        AUDIT(project, source.stem, set(declarations), source)
    generated = project / f"generated-ledger-{cutoff}"
    if generate_modules is None:
        GENERATE["write"](generated, cutoff, width, block, adaptive, gap_block, packed_recurrence)
    else:
        generate_modules(generated)
    audit_generated(project, generated)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("imports", type=Path, nargs="?")
    parser.add_argument("--cutoff", type=int, default=13)
    parser.add_argument("--width", type=int, default=60)
    parser.add_argument("--block", type=int, default=12)
    parser.add_argument("--adaptive-prefix", action="store_true")
    parser.add_argument("--gap-block", type=int, default=0,
                        help="target gaps per module, keeping each lower size intact")
    parser.add_argument("--packed-recurrence", action="store_true")
    args = parser.parse_args()
    if args.width < 1 or args.block < 1:
        parser.error("width and block must be positive")
    if args.gap_block < 0 or (args.gap_block and not args.adaptive_prefix):
        parser.error("a positive gap block is available only for adaptive prefixes")
    check(args.project.resolve(), args.imports.resolve() if args.imports else None,
          args.cutoff, args.width, args.block, args.adaptive_prefix, args.gap_block,
          args.packed_recurrence)
