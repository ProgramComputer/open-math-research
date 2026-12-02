"""Check the projected identity from the literal permutation enumerators."""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean"
AUDIT = runpy.run_path(str(LEAN / "fourier-wide-interlacing" / "check.py"))
ROOT = "OriginalThreeCycleProjection"
MODULES = {
    ROOT, "CycleSupport", "PhysicalCompanionSigns", "PhysicalTripleSigns", "BoxGeometry", "RadialLedger", "OriginalFourTerms", "OriginalPointedRows", "FirstCycleCoefficients",
    "PointedCycleExp", "NeighborConvolution", "ProjectedFourTerms", "Subdivision",
    "ThreeCyclePhysical", "ThreeCycleProducts", "ThreeCycleCosineFloor", "ThreeCycleWeightedSum",
}

if __name__ == "__main__":
    AUDIT["main"](ROOT, MODULES, "RepositoryQuotientAudit.original_three_cycle_projection",
                  (HERE, LEAN / "two-cycle-determinant"))
