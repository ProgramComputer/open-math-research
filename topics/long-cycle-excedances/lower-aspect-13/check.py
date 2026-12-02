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
NEW = {
    ROOT, "LowerAspect13Trace", "LowerAspect13ActualLog",
    "LowerAspect13PoleDecomposition", "LowerAspect13Harmonic", "LowerAspect13Phase",
    "LowerAspect13PhaseScalars", "LowerAspect13MinorSums", "LowerAspect13MinorArithmetic",
    "LowerAspect13MinorCertificate", "LowerAspect13MinorMath", "RationalAmplitudeRadial",
}


def plan():
    dirs = (
        HERE, TOPIC / "aspect-18", MIDDLE / "two-circles", MIDDLE / "centered",
        MIDDLE / "minor-residues", TOPIC / "aspect-20/high-exterior",
        TOPIC / "small-row-windows", TOPIC / "finite-suppression",
        TOPIC / "finite-increment-grid", TOPIC / "weighted-cycle-bound", *BASE["SOURCE_DIRS"],
        *(p for p in sorted(LEAN.glob("fourier-*")) if p.is_dir()),
    )
    ordered, frozen = BASE["plan"](ROOT, NEW, dirs)
    WIDE["apply_fourier_ports"](ordered)
    return ordered, frozen


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("--retained-imports", type=Path)
    args = parser.parse_args()
    ordered, frozen = plan()
    project = args.project.resolve()
    archive = args.retained_imports.resolve(strict=True) if args.retained_imports else None
    common = runpy.run_path(str(LEAN / "common-pin/check.py"))
    BASE["start"](project, archive, common)
    BASE["compile_closure"](project, ordered, frozen, new=NEW, final=FINAL, strict=True)


if __name__ == "__main__":
    main()
