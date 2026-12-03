"""Build and replay the lower-size contour components at the pinned toolchain."""
from argparse import ArgumentParser
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
TOPIC = HERE.parent
MIDDLE = TOPIC / "aspect-20/middle"
LEAN = TOPIC / "lean"
WIDE = runpy.run_path(str(LEAN / "fourier-wide-interlacing/check.py"))
BASE = WIDE["BASE"]
ROOT = "LowerAspect13Contour"
FINAL = "RepositoryQuotientAudit.original_lower_aspect13_of_budget"
COMPLETE_ROOT = "OriginalLowerAspect13Interlacing"
COMPLETE_FINAL = "RepositoryQuotientAudit.original_lower_aspect13_interlacing"
LEDGER = "LowerAspect13AllBoxes"
COMPLETE_NEW = {COMPLETE_ROOT, "LowerAspect13Box", "OriginalSmallWideOrderedExterior"}
NEW = {
    ROOT, "LowerAspect13Trace", "LowerAspect13ActualLog",
    "LowerAspect13PoleDecomposition", "LowerAspect13Harmonic", "LowerAspect13Phase",
    "LowerAspect13PhaseScalars", "LowerAspect13MinorSums", "LowerAspect13MinorArithmetic",
    "LowerAspect13MinorCertificate", "LowerAspect13MinorMath", "RationalAmplitudeRadial",
    "IntermediateCircleNumerator", "IntermediateScaledTrace",
}


def plan(complete=False):
    dirs = (
        HERE, TOPIC / "aspect-18", MIDDLE / "two-circles", MIDDLE / "centered",
        MIDDLE / "minor-residues", TOPIC / "aspect-20/high-exterior",
        TOPIC / "small-row-windows", TOPIC / "finite-suppression",
        TOPIC / "finite-increment-grid", TOPIC / "weighted-cycle-bound", *BASE["SOURCE_DIRS"],
        *(p for p in sorted(LEAN.glob("fourier-*")) if p.is_dir()),
    )
    ordered, frozen = BASE["plan"](COMPLETE_ROOT if complete else ROOT,
                                  NEW | COMPLETE_NEW if complete else NEW, dirs,
                                  provided={LEDGER} if complete else set())
    WIDE["apply_fourier_ports"](ordered)
    return ordered, frozen


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("--retained-imports", type=Path)
    parser.add_argument("--complete", action="store_true", help="replay the full lower-size theorem")
    parser.add_argument("--jobs", type=int, default=2, help="parallel jobs for generated modules")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("supply a positive generated module job count")
    ordered, frozen = plan(args.complete)
    project = args.project.resolve()
    archive = args.retained_imports.resolve(strict=True) if args.retained_imports else None
    common = runpy.run_path(str(LEAN / "common-pin/check.py"))
    BASE["start"](project, archive, common)
    if not args.complete:
        BASE["compile_closure"](project, ordered, frozen, new=NEW, final=FINAL, strict=True)
        return
    before = {name: source for name, source in ordered.items() if name != COMPLETE_ROOT}
    BASE["compile_closure"](project, before, frozen, new=NEW | (COMPLETE_NEW - {COMPLETE_ROOT}),
                            final=FINAL, strict=True)
    original = runpy.run_path(str(MIDDLE / "two-circles/check-original.py"))
    original["compile_generated"](project, common, args.jobs, generated_root=LEDGER,
                                  generators=((HERE / "generate_amplitude.py", ()),))
    BASE["compile_closure"](project, ordered, frozen, new={COMPLETE_ROOT}, final=COMPLETE_FINAL,
                            reuse=True, strict=True)


if __name__ == "__main__":
    main()
