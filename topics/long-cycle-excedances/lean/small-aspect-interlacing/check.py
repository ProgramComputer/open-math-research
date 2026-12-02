"""Replay the original permutation theorem using the bounded-aspect source planner."""
import importlib.util
from pathlib import Path


HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("bounded", HERE.parent / "angular-interlacing/check.py")
bounded = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bounded)
bounded.SOURCE_DIRS = (HERE, *bounded.SOURCE_DIRS)
bounded.ROOT = "OriginalSmallAspectInterlacing"
bounded.NEW = {
    bounded.ROOT, "SmallAspectDeterminant", "SmallAspectCutoffCosts", "SmallAspectMargins",
    "RepositoryMultipleAtom", "AtomMultipleCost", "ScaledMultipleBudget", "CutoffSinglePrimitive",
}
bounded.FINAL = "RepositoryQuotientAudit.original_small_aspect_interlacing"

if __name__ == "__main__":
    bounded.main()
