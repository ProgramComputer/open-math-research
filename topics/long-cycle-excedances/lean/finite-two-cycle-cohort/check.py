"""Build the quantified cutoff-95 two-cycle cohort."""

from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
WIDE = runpy.run_path(str(LEAN / "fourier-wide-interlacing/check.py"))

if __name__ == "__main__":
    WIDE["main"](
        root="FiniteTwoCycleProofK95",
        checked={
            "FiniteTwoCycleWindows", "FiniteTwoCycleCertificate", "FiniteTwoCyclePrefixRows",
            "FiniteTwoCycleDataK95", "FiniteTwoCycleProofK95",
        },
        final="RepositoryQuotientAudit.FiniteTwoCycleCutoff95.original_pairs",
        extra_dirs=(HERE, LEAN / "finite-two-cycle-prefix", LEAN / "finite-halfaxis", LEAN / "finite-halfaxis-block",
                    LEAN / "compact-rows", LEAN / "two-cycle-determinant"),
    )
