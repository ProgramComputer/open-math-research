"""Replay the upper-four pole costs at cutoff 1000."""
import importlib.util
from pathlib import Path


HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("bounded", HERE.parent / "angular-interlacing/check.py")
bounded = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bounded)
root = "UpperFourPoleCosts"
checks = {
    root, "UpperFourEnvelope",
}
final = "OpenMathResearch.LongCycleExcedances.upper_four_multiple_head"

if __name__ == "__main__":
    bounded.main(root, checks, final, (HERE, *bounded.SOURCE_DIRS))
