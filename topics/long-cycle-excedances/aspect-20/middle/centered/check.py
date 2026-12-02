"""Replay the original intermediate centered-row and root adapters."""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
TOPIC = HERE.parents[2]
WIDE = runpy.run_path(str(TOPIC / "lean/fourier-wide-interlacing/check.py"))


if __name__ == "__main__":
    root = "RepositoryIntermediateWideCenteredRows"
    WIDE["main"](
        root=root,
        checked={root, "RepositoryFourierPairedRows"},
        final="RepositoryQuotientAudit.original_intermediate_aspect20_interlacing_of_boundary",
        extra_dirs=(
            HERE, HERE.parent / "minor-residues", TOPIC / "aspect-20/high-exterior",
            TOPIC / "small-row-windows", TOPIC / "finite-suppression",
            TOPIC / "finite-increment-grid", TOPIC / "weighted-cycle-bound",
        ),
    )
