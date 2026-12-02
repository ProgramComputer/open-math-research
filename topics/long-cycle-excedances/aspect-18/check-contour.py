"""Rebuild the original root transfer with parametric contour errors."""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
TOPIC = HERE.parent
MIDDLE = TOPIC / "aspect-20/middle"
WIDE = runpy.run_path(str(TOPIC / "lean/fourier-wide-interlacing/check.py"))


if __name__ == "__main__":
    root = "Aspect18OriginalMinorSums"
    WIDE["main"](
        root=root,
        checked={
            root, "IntermediateAspect18Contour", "Aspect18MinorArithmetic",
            "IntermediateMinorArithmetic", "IntermediateMinorGeometry", "RepositoryIntermediateWideMinorSums",
            "FourierParametricMargin", "FourierContourReadout", "FourierPairedRows",
            "RepositoryFourierPairedRows", "RepositoryWidePhaseTransfer",
            "RepositoryMediumWideRootTransfer", "OriginalWideScaledTraceBoundary",
            "IntermediateScaledTrace", "OriginalIntermediateTwoCircleTrace",
        },
        final="RepositoryQuotientAudit.original_intermediate_aspect18_minor_caps",
        extra_dirs=(
            HERE, MIDDLE / "centered", MIDDLE / "minor-residues", MIDDLE / "two-circles", TOPIC / "aspect-20/high-exterior",
            TOPIC / "small-row-windows", TOPIC / "finite-suppression",
            TOPIC / "finite-increment-grid", TOPIC / "weighted-cycle-bound",
        ),
    )
