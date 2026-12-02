"""Rebuild the original aspect-18 interlacing proof and its generated ledger."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
TOPIC = HERE.parent
MIDDLE = TOPIC / "aspect-20/middle"
LEAN = TOPIC / "lean"
ORIGINAL = runpy.run_path(str(MIDDLE / "two-circles/check-original.py"))
BASE = ORIGINAL["BASE"]
WIDE = ORIGINAL["WIDE"]
FINAL = "OriginalIntermediateAspect18Interlacing"
FINAL_THEOREM = "RepositoryQuotientAudit.original_intermediate_aspect18_interlacing"
LEDGER = "Aspect18AllHeights"
UPDATED = {
    "IntermediateAspect18Contour", "Aspect18MinorArithmetic", "Aspect18OriginalMinorSums",
    "IntermediateMinorArithmetic", "IntermediateMinorGeometry", "RepositoryIntermediateWideMinorSums",
    "FourierParametricMargin", "FourierContourReadout", "FourierPairedRows",
    "RepositoryFourierPairedRows", "RepositoryWidePhaseTransfer", "RepositoryMediumWideRootTransfer",
    "OriginalWideScaledTraceBoundary", "IntermediateScaledTrace", "OriginalIntermediateTwoCircleTrace",
    "RationalAmplitudeArithmetic", "RationalAmplitudeScalar", "RationalAmplitudeScalarRead",
    "RationalAmplitudeRadial", "RationalAmplitudeSelection", "RationalAmplitudeActualFrequency",
}


def plan():
    dirs = (
        HERE, MIDDLE / "two-circles", MIDDLE / "centered", MIDDLE / "minor-residues",
        TOPIC / "aspect-20/high-exterior", TOPIC / "small-row-windows", TOPIC / "finite-suppression",
        TOPIC / "finite-increment-grid", TOPIC / "weighted-cycle-bound", *BASE["SOURCE_DIRS"],
        *(p for p in sorted(LEAN.glob("fourier-*")) if p.is_dir()),
    )
    ordered, frozen = BASE["plan"](FINAL, UPDATED | {FINAL}, dirs, provided={LEDGER})
    WIDE["apply_fourier_ports"](ordered)
    return ordered, frozen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, nargs="?")
    parser.add_argument("--retained-imports", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--plan", action="store_true")
    args = parser.parse_args()
    ordered, frozen = plan()
    front = {name: data for name, data in ordered.items() if name != FINAL}
    if args.plan:
        print("Tracked pre-ledger modules:", " ".join(front))
        print("Generated ledger:", LEDGER)
        print("Tracked post-ledger module:", FINAL)
        print("Frozen imports:", " ".join(sorted(frozen)))
        return
    if args.project is None or args.jobs < 1:
        parser.error("supply a fresh project directory and a positive job count")
    project = args.project.resolve()
    archive = args.retained_imports.resolve(strict=True) if args.retained_imports else None
    common = runpy.run_path(str(LEAN / "common-pin/check.py"))
    BASE["start"](project, archive, common)
    BASE["compile_closure"](
        project, front, frozen, new=UPDATED,
        final="RepositoryQuotientAudit.original_intermediate_aspect18_minor_caps",
        strict=True,
    )
    ORIGINAL["compile_generated"](project, common, args.jobs, generated_root=LEDGER,
                                   generators=((HERE / "generate_amplitude.py", ()),))
    BASE["compile_closure"](project, ordered, frozen, new={FINAL}, final=FINAL_THEOREM,
                            reuse=True, strict=True)


if __name__ == "__main__":
    main()
