"""Replay the upper-six determinant at cutoff 1000."""
import importlib.util
from pathlib import Path


HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("bounded", HERE.parent / "angular-interlacing/check.py")
bounded = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bounded)
root = "UpperSix1000Determinant"
checks = {
    root, "UpperSix1000Envelope", "UpperSix1000PoleCosts",
}
final = "RepositoryQuotientAudit.original_middle_aspect_determinant_at_1000"

if __name__ == "__main__":
    bounded.main(root, checks, final, (HERE, *bounded.SOURCE_DIRS))
