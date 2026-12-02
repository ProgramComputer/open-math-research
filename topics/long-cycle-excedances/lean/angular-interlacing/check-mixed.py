"""Check the remaining literal phase-cell criterion on the complete bounded range."""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
TOPIC = LEAN.parent
WIDE = runpy.run_path(str(LEAN / "fourier-wide-interlacing/check.py"))

if __name__ == "__main__":
    root = "OriginalIntermediateSignCompletion"
    WIDE["main"](
        root=root,
        checked={root, "IntermediateMixedWindows", "RepositoryStrictHalfWindows",
                 "OriginalFiniteExterior", "IntermediateOrderedExterior"},
        final="RepositoryQuotientAudit.original_bounded_intermediate_interlacing_of_cells",
        extra_dirs=(LEAN / "finite-halfaxis", TOPIC / "small-row-windows",
                    TOPIC / "finite-increment-grid", TOPIC / "finite-suppression",
                    TOPIC / "weighted-cycle-bound"),
    )
