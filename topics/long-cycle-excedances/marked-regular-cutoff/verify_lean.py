"""Compile and replay the transfer from a rational slab to the original roots."""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean"
AUDIT = runpy.run_path(str(LEAN / "fourier-wide-interlacing" / "check.py"))
ROOT = "MarkedCutoffInputs"
MODULES = {
    "AtomDegree",
    "DegreeSensitiveMark",
    "FirstRegularBin",
    "MarkedCutoffInputs",
    "MarkedRegular",
    "OccupationAtom",
    "OccupationAtomCost",
    "OccupationBin",
    "OccupationCostFold",
    "OccupationCosts",
    "OccupationCutoffLoss",
    "OccupationDeterminant",
    "OccupationGeometry",
    "OccupationHead",
    "OccupationHeadBin",
    "OccupationHeadCenter",
    "OccupationHeadInsertion",
    "OccupationInstance",
    "OccupationKernel",
    "OccupationLinear",
    "OccupationMarkBinTick",
    "OccupationMarkedBin",
    "OccupationMarkedStar",
    "OccupationOmittedRow",
    "OccupationParameters",
    "OccupationPhaseEntrance",
    "OccupationPhysicalEntrance",
    "OccupationPrincipal",
    "OccupationResidual",
    "OccupationRow",
    "OccupationSlabBridge",
    "OccupationSlabOmitted",
    "OccupationSlabSum",
    "OccupationSlabTable",
    "OccupationSlabWeights",
    "OccupationStar",
    "OccupationSumJoin",
    "OccupationTail",
    "OccupationUniform",
    "OccupationUniformMark",
    "OccupationValue",
    "OriginalMarkedMass",
    "OriginalOccupationDeterminant",
    "OriginalOccupationInterlacing",
    "OriginalOccupationPhaseWindow",
    "WeightedOccupation",
}

if __name__ == "__main__":
    paths = (HERE, HERE / "arithmetic", LEAN / "all-sizes-high-cutoff", LEAN / "finite-halfaxis",
             HERE.parent / "small-row-windows", HERE.parent / "finite-increment-grid",
             HERE.parent / "finite-suppression", HERE.parent / "weighted-cycle-bound")
    AUDIT["main"](ROOT, MODULES, "RepositoryQuotientAudit.original_occupation_interlacing", paths)
