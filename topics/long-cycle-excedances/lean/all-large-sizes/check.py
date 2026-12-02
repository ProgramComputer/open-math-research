"""Build the single all-large-sizes theorem from the premise-free aspect theorems."""
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
wide = runpy.run_path(str(LEAN / "fourier-wide-interlacing/check.py"))
root = "OriginalAllLargeSizes"
checks = {root, "OriginalSmallAspectInterlacing", "RepositoryBoundedInterlacing",
          "RepositoryWideInterlacing", "RepositoryEarlySector"}
if __name__ == "__main__":
    wide["main"](root, checks, "RepositoryQuotientAudit.original_all_large_sizes",
                 (HERE, LEAN / "small-aspect-interlacing", LEAN / "early-sector"))
