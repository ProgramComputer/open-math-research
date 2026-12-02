"""Replay the original determinant margin for the upper-three slab."""
import importlib.util
from pathlib import Path


HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("bounded", HERE.parent / "angular-interlacing/check.py")
bounded = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bounded)
root = "SmallAspectDeterminant"
checks = {
    root, "SmallAspectCutoffCosts",
}
final = "RepositoryQuotientAudit.original_small_aspect_upper_three_determinant"

if __name__ == "__main__":
    bounded.main(root, checks, final, (HERE, *bounded.SOURCE_DIRS))
