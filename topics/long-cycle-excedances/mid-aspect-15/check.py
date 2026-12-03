"""Compile and replay both original middle-aspect interlacing theorems."""
from argparse import ArgumentParser
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
TOPIC = HERE.parent
MIDDLE = TOPIC / "aspect-20/middle"
LEAN = TOPIC / "lean"
LOWER = TOPIC / "lower-aspect-13"
WIDE = runpy.run_path(str(LEAN / "fourier-wide-interlacing/check.py"))
BASE = WIDE["BASE"]
ROOT = "OriginalMidAspectInterlacing"
FINAL = "RepositoryQuotientAudit.original_mid_aspect16_interlacing"
PRE_FINAL = "RepositoryQuotientAudit.original_mid_aspect_of_budgets"
LEDGER = "MidAspectAllBoxes"
PROVIDED = {LEDGER, "MidAspect15Minor", "MidAspect16Minor"}
LOWER_CHECK = runpy.run_path(str(LOWER / "check.py"))
NEW = (LOWER_CHECK["NEW"] - {"LowerAspect13Contour"}) | {
    "MidAspectHarmonic", "MidAspectContour", "LowerAspect13Box", ROOT,
}


def plan():
    dirs = (
        HERE, LOWER, TOPIC / "aspect-18", MIDDLE / "two-circles", MIDDLE / "centered",
        MIDDLE / "minor-residues", TOPIC / "aspect-20/high-exterior",
        TOPIC / "small-row-windows", TOPIC / "finite-suppression",
        TOPIC / "finite-increment-grid", TOPIC / "weighted-cycle-bound", *BASE["SOURCE_DIRS"],
        *(p for p in sorted(LEAN.glob("fourier-*")) if p.is_dir()),
    )
    ordered, frozen = BASE["plan"](ROOT, NEW, dirs, provided=PROVIDED)
    WIDE["apply_fourier_ports"](ordered)
    return ordered, frozen


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, nargs="?")
    parser.add_argument("--retained-imports", type=Path)
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--jobs", type=int, default=2, help="parallel jobs for generated modules")
    args = parser.parse_args()
    ordered, frozen = plan()
    if args.plan:
        print("Tracked modules:", " ".join(ordered))
        print("Frozen imports:", " ".join(sorted(frozen)))
        return
    if args.project is None or args.jobs < 1:
        parser.error("supply a fresh project directory and a positive job count")
    project = args.project.resolve()
    archive = args.retained_imports.resolve(strict=True) if args.retained_imports else None
    common = runpy.run_path(str(LEAN / "common-pin/check.py"))
    BASE["start"](project, archive, common)
    front = {name: source for name, source in ordered.items() if name != ROOT}
    BASE["compile_closure"](project, front, frozen, new=NEW - {ROOT}, final=PRE_FINAL, strict=True)
    original = runpy.run_path(str(MIDDLE / "two-circles/check-original.py"))
    original["compile_generated"](project, common, args.jobs, generated_root=LEDGER,
                                  generators=((HERE / "generate_ledger.py", ()),))
    BASE["compile_closure"](project, ordered, frozen, new={ROOT}, final=FINAL, reuse=True, strict=True)


if __name__ == "__main__":
    main()
