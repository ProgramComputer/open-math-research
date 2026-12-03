"""Compile and replay the original short residual theorem."""

from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
WIDE = runpy.run_path(str(LEAN / "fourier-wide-interlacing/check.py"))
SCOPE = {"FiniteResidualRange", *(f"FiniteResidualDataK{k}" for k in range(8,12)),
         *(f"FiniteResidualCutoff{k}" for k in range(8,12))}

if __name__ == "__main__":
    WIDE["main"](
        root="FiniteResidualRange",
        checked=SCOPE,
        final="RepositoryQuotientAudit.original_short_finite_residual",
        extra_dirs=(HERE, LEAN / "finite-halfaxis", LEAN / "finite-halfaxis-block", LEAN / "compact-rows"),
    )
