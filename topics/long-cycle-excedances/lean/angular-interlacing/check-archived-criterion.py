"""Check the original-row adapter for a consecutive interval of archived ranks."""

from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
TOPIC = LEAN.parent
WIDE = runpy.run_path(str(LEAN / "fourier-wide-interlacing/check.py"))


if __name__ == "__main__":
    WIDE["main"](
        root="Cutoff13Entrance",
        checked={"ArchivedRankSlice", "ArchivedMixedCriterion", "Cutoff13Entrance"},
        final="RepositoryQuotientAudit.cutoff13_entrance_loads",
        extra_dirs=(LEAN / "finite-halfaxis", TOPIC / "intermediate/witness-ledger"),
    )
