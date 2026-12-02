"""Check the original wide-aspect rows from size one thousand."""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
TOPIC = HERE.parents[1]
WIDE = runpy.run_path(str(HERE.parent / "fourier-wide-interlacing/check.py"))

if __name__ == "__main__":
    root = "IntermediateWideOriginal"
    WIDE["main"](
        root=root,
        checked={root, "OriginalHighExterior", "RepositoryMediumWideRootTransfer",
                 "IntermediateCauchyOriginal", "RepositorySmallMinorSums"},
        final="RepositoryQuotientAudit.original_intermediate_wide_interlacing",
        extra_dirs=(HERE, HERE.parent / "intermediate-cauchy", TOPIC / "aspect-20/high-exterior",
                    TOPIC / "small-row-windows", TOPIC / "finite-increment-grid",
                    TOPIC / "finite-suppression", TOPIC / "weighted-cycle-bound"),
    )
