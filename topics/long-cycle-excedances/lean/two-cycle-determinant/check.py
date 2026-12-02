"""Check the original two-cycle row, its signed projection and the odd-pole bounds."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
WIDE = runpy.run_path(str(LEAN / "fourier-wide-interlacing/check.py"))
BASE = WIDE["BASE"]
MODULES = {
    "TwoCycleRow", "TwoCycleSquare", "TwoCycleRowProjection", "TwoCycleKernels",
    "TwoCyclePower", "TwoCycleProjection", "TwoCycleMoment", "TwoCycleFirstMode",
    "TwoCycleHalfBounds", "TwoCycleMomentBounds", "TwoCycleOriginalDeterminant",
}



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", nargs="?", type=Path)
    parser.add_argument("--retained-imports", type=Path)
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--original", action="store_true", help="include the original root lists")
    args = parser.parse_args()
    endpoint = "TwoCycleOriginalDeterminant"
    final = "OpenMathResearch.LongCycleExcedances.two_cycle_original_determinant"
    checked = MODULES.copy()
    if args.original:
        endpoint = "TwoCycleOriginalInterlacing"
        final = "RepositoryQuotientAudit.original_intermediate_two_cycle_interlacing"
        checked.update({endpoint, "PointedMiddleInterlacing"})
    topic = LEAN.parent
    directories = (HERE, LEAN / "finite-halfaxis", topic / "small-row-windows",
                   topic / "finite-increment-grid", topic / "finite-suppression",
                   topic / "weighted-cycle-bound", *BASE["SOURCE_DIRS"])
    ordered, frozen = BASE["plan"](endpoint, checked, directories)
    WIDE["apply_fourier_ports"](ordered)
    if args.plan:
        print("Repository modules:", " ".join(ordered))
        print("Supplying modules:", " ".join(sorted(frozen)))
        return
    if args.project is None:
        parser.error("supply a fresh output directory")
    project = args.project.resolve()
    archive = args.retained_imports.resolve(strict=True) if args.retained_imports else None
    common = runpy.run_path(str(LEAN / "common-pin/check.py"))
    BASE["start"](project, archive, common)
    BASE["compile_closure"](project, ordered, frozen, new=checked, final=final, strict=True)


if __name__ == "__main__":
    main()
