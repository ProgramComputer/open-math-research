"""Build the pointwise marking lemma and the original regular-bin mass."""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean"
AUDIT = runpy.run_path(str(LEAN / "fourier-wide-interlacing" / "check.py"))
ROOT = "MarkedCutoffInputs"
MODULES = {ROOT, "OriginalOccupationInterlacing", "OriginalOccupationDeterminant", "OccupationSumJoin", "OccupationHeadCenter", "OccupationHeadInsertion", "OccupationSlabOmitted", "OccupationInstance", "OccupationCostFold", "OccupationHeadBin", "OccupationParameters", "OccupationSlabBridge", "OccupationSlabTable", "OccupationSlabSum", "OccupationSlabWeights", "OccupationDeterminant", "OccupationOmittedRow", "OccupationUniformMark", "OccupationPrincipal", "OccupationHead", "OccupationCutoffLoss", "OccupationUniform", "OccupationAtomCost", "OccupationMarkedStar", "OccupationMarkedBin", "OccupationRow", "OccupationGeometry", "OccupationCosts", "OccupationLinear", "OccupationStar", "FirstRegularBin", "MarkedRegular", "OccupationAtom", "OccupationValue", "OccupationTail", "OccupationResidual", "OriginalMarkedMass", "DegreeSensitiveMark", "WeightedOccupation", "AtomDegree", "OccupationKernel", "OccupationBin"}

if __name__ == "__main__":
    AUDIT["main"](ROOT, MODULES, "OpenMathResearch.LongCycleExcedances.marked_cutoff_inputs",
                  (HERE, HERE / "arithmetic"))
