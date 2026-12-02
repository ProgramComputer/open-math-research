"""Check the unpointed intermediate determinant adapter on the research pin."""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
TOPIC = LEAN.parent
WIDE = runpy.run_path(str(LEAN / "fourier-wide-interlacing/check.py"))

if __name__ == "__main__":
    WIDE["main"](
        root="OriginalIntermediateDeterminant",
        checked={"OriginalIntermediateDeterminant"},
        final="RepositoryQuotientAudit.original_bounded_intermediate_interlacing_of_determinant",
        extra_dirs=(LEAN / "all-sizes-high-cutoff", LEAN / "finite-halfaxis",
                    TOPIC / "small-row-windows", TOPIC / "finite-increment-grid",
                    TOPIC / "finite-suppression", TOPIC / "weighted-cycle-bound"),
    )
