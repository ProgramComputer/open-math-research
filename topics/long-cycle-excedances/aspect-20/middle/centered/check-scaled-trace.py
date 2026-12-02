"""Replay the original intermediate centered-row and root adapters."""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
TOPIC = HERE.parents[2]
WIDE = runpy.run_path(str(TOPIC / "lean/fourier-wide-interlacing/check.py"))


if __name__ == "__main__":
    root = "OriginalWideScaledTraceBoundary"
    WIDE["main"](
        root=root,
        checked={root, "RepositoryFourierPairedRows"},
        final="RepositoryQuotientAudit.original_fourier_boundary_pair_of_scaled_trace",
        extra_dirs=(HERE,),
    )
