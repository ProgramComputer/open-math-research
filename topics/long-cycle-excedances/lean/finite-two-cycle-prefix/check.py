"""Build the original two-cycle pilot with an exact short exterior prefix."""

from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
WIDE = runpy.run_path(str(LEAN / "fourier-wide-interlacing/check.py"))

if __name__ == "__main__":
    WIDE["main"](
        root="FiniteTwoCycleProofK65",
        checked={
            "FinitePrefixIntervalArithmetic", "FinitePrefixIntervalSound", "FinitePrefixExterior",
            "FiniteTwoCycleDataK65", "FiniteTwoCycleProofK65",
        },
        final="RepositoryQuotientAudit.FiniteTwoCycleCutoff65.original_pair_193",
        extra_dirs=(HERE, LEAN / "finite-halfaxis", LEAN / "finite-halfaxis-block",
                    LEAN / "compact-rows", LEAN / "two-cycle-determinant"),
    )
