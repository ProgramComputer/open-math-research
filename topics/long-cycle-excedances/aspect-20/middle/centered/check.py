"""Replay the pointwise trace bound and both original Fourier boundary terms."""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
TOPIC = HERE.parents[2]
WIDE = runpy.run_path(str(TOPIC / "lean/fourier-wide-interlacing/check.py"))


if __name__ == "__main__":
    root = "OriginalIntermediateTwoCircleTrace"
    WIDE["main"](
        root=root,
        checked={root, "IntermediateScaledTrace", "OriginalWideScaledTraceBoundary"},
        final="RepositoryQuotientAudit.original_scaled_trace_of_circle_budget",
        extra_dirs=(HERE, HERE.parent / "two-circles"),
    )
