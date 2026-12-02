#!/usr/bin/env python3
"""Check the high-cutoff all-size theorem and both original finite criteria."""

import argparse
from hashlib import sha256
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
WIDE = runpy.run_path(str(LEAN / "fourier-wide-interlacing/check.py"))
BASE = WIDE["BASE"]
FIRST_DIR = LEAN / "early-first-split"
ROOT = "ReducedFiniteCriterion"
CHECKED = {ROOT, "OriginalAllSizesHighCutoff", "IntermediateLiteralInterlacing"}
FINAL = "LargeSizeStatementComparison.literal_all_cutoffs_iff_finite_3334"


def first_split_objects(project, common):
    # The existing certificate emitter's check.py imports its sibling emit.py.
    sys.path.insert(0, str(FIRST_DIR))
    try:
        first = runpy.run_path(str(FIRST_DIR / "check.py"))
    finally:
        sys.path.pop(0)
    digest = sha256((FIRST_DIR / "first-split.jsonl").read_bytes()).hexdigest()
    if digest != first["DATA_SHA"]:
        raise ValueError(f"Unexpected first-split data SHA-256: {digest}")
    print(f"47 finite first-split certificates, data-sha256={digest}", flush=True)

    assembly = project / ".lake/build/lib/lean/LongCycleFinite/Assembly.olean"
    if not assembly.is_file():
        common["run"](project, "lake", "--wfail", "build", "+LongCycleFinite.Assembly")
    generated = project / "first-split-inputs"
    generated.mkdir()
    first["emit_cases"](generated)
    build = first["BUILD"]
    for k in first["CUTOFFS"]:
        name = f"FirstSplitCase{k}"
        build(project, generated / (name + ".lean"), name, (f"{name}.strict",))
    name = "FirstSplitFinite"
    build(project, generated / (name + ".lean"), name, ("finite_first_split_strict",))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", nargs="?", type=Path)
    parser.add_argument("--retained-imports", type=Path)
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--sharp", action="store_true",
                        help="check the cutoff-1667 theorem and the finite criterion outside the four bands")
    parser.add_argument("--thousand", action="store_true",
                        help="check the cutoff-1000 theorem and its remaining finite criterion")
    args = parser.parse_args()
    root, checked, final = ROOT, CHECKED, FINAL
    if args.sharp or args.thousand:
        root = "SharpFiniteCriterion"
        checked = {root, "SharpAllSizes", "OriginalAllSizesHighCutoff", "ReducedFiniteCriterion",
                   "IntermediateLiteralInterlacing", "IntermediateOriginalInterlacing",
                   "SharpSmallAspectDeterminant", "IntermediateOrderedExterior", "LiteralCycleLengthStatement"}
        final = "LargeSizeStatementComparison.literal_all_cutoffs_iff_remaining_pairs"
    if args.thousand:
        root = "ThousandFiniteCriterion"
        checked |= {root, "ThousandAllSizes", "UpperFourDeterminant", "UpperSix1000Determinant"}
        final = "LargeSizeStatementComparison.literal_all_cutoffs_iff_remaining_below_1000"
    dirs = (HERE, FIRST_DIR, LEAN / "all-large-sizes", LEAN / "small-aspect-interlacing",
            LEAN / "early-sector", *BASE["SOURCE_DIRS"],
            *(path for path in sorted(LEAN.glob("fourier-*")) if path.is_dir()))
    ordered, frozen = BASE["plan"](root, checked, dirs, provided={"FirstSplitFinite"})
    WIDE["apply_fourier_ports"](ordered)
    if args.plan:
        for module, (source, data) in ordered.items():
            print(f"{module} {source.relative_to(BASE['REPO'])} {sha256(data).hexdigest()}")
        print("Frozen imports:", " ".join(sorted(frozen)))
        print("Generated prerequisite: FirstSplitFinite from 47 finite first-split cases")
        return
    if args.project is None:
        parser.error("a fresh project directory is required unless --plan is given")
    project = args.project.resolve()
    archive = args.retained_imports.resolve(strict=True) if args.retained_imports else None
    common = runpy.run_path(str(LEAN / "common-pin/check.py"))
    BASE["start"](project, archive, common)
    first_split_objects(project, common)
    BASE["compile_closure"](project, ordered, frozen, new=checked, final=final, strict=True)


if __name__ == "__main__":
    main()
