"""Check the uniform high-angle determinant and its signed original windows."""

from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
WIDE = runpy.run_path(str(HERE.parent / "fourier-wide-interlacing/check.py"))


if __name__ == "__main__":
    WIDE["main"](
        root="HighAnglePhaseWindow",
        checked={
            "HighAnglePrimitiveMass", "HighAnglePoleTwelve", "HighAnglePoleLattice",
            "HighAngleScalarCaps", "HighAngleOccupiedMass", "HighAngleStarMass",
            "HighAngleCoefficientMass", "HighAngleLiteralCosts",
            "HighAngleOriginalDeterminant", "OriginalDeterminantPhaseWindow", "HighAnglePhaseWindow",
        },
        final="RepositoryQuotientAudit.original_high_angle_window",
        extra_dirs=(HERE.parent / "finite-halfaxis",),

    )
