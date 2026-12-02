"""Replay the original permutation theorem using the bounded-aspect source planner."""
import importlib.util
from pathlib import Path


HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("bounded", HERE.parent / "angular-interlacing/check.py")
bounded = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bounded)
root = "OriginalSmallAspectInterlacing"
checks = {
    root, "SmallAspectDeterminant", "SmallAspectCutoffCosts", "SmallAspectMargins",
    "RepositoryMultipleAtom", "AtomMultipleCost", "ScaledMultipleBudget", "CutoffSinglePrimitive",
}
final = "RepositoryQuotientAudit.original_small_aspect_interlacing"

if __name__ == "__main__":
    bounded.main(root, checks, final, (HERE, *bounded.SOURCE_DIRS))
