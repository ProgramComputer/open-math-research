"""Compile and replay the two original companion-pole interlacing theorems."""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
mid = runpy.run_path(str(HERE.parent / "mid-aspect-15/check.py"))
ROOT = "OriginalCompanionBands"
LEDGER = "CompanionAllBoxes"

if __name__ == "__main__":
    mid["main"](root=ROOT, new=(mid["NEW"] - {mid["ROOT"]}) | {
        "ConjugateHarmonic", "CompanionRadial", ROOT,
    }, final="RepositoryQuotientAudit.original_companion_aspect14_interlacing",
        ledger=LEDGER, provided={LEDGER, "CompanionAspect13Minor", "CompanionAspect14Minor"},
        here=HERE, extra_dirs=(HERE,))
