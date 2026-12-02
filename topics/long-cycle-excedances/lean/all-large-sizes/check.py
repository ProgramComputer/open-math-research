"""Build the single all-large-sizes theorem from the premise-free aspect theorems."""
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
wide = runpy.run_path(str(LEAN / "fourier-wide-interlacing/check.py"))
root = "AllLargeOriginalComparison"
checks = {root, "OriginalAllLargeSizes", "LiteralCycleLengthStatement", "OriginalSmallAspectInterlacing", "RepositoryBoundedInterlacing",
          "RepositoryWideInterlacing", "RepositoryEarlySector"}
if __name__ == "__main__":
    wide["main"](root, checks, "LargeSizeStatementComparison.from_large_lower_size",
                 (HERE, LEAN / "small-aspect-interlacing", LEAN / "early-sector"))
