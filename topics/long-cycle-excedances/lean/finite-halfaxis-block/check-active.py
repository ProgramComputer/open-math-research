"""Build the active-block sign proof on two original cutoff-nine pairs."""

from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
WIDE = runpy.run_path(str(LEAN / "fourier-wide-interlacing/check.py"))

if __name__ == "__main__":
    WIDE["main"](
        root="ActiveCutoffNineProof",
        checked={
            "ActiveSignArithmetic", "ActiveSignBounds", "ActiveSignSeries", "ActiveSignTails",
            "ActiveSignSlice", "ActiveSignDyadicSound", "ActiveHalfAxis",
            "ActiveCutoffNineData", "ActiveCutoffNineProof",
        },
        final="RepositoryQuotientAudit.ActiveCutoffNine.original_cutoff_nine_37",
        extra_dirs=(HERE, LEAN / "finite-halfaxis", LEAN / "compact-rows"),
    )
