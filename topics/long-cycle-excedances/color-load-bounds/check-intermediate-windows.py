"""Compile the signed-root theorem for the original intermediate permutations."""
import argparse
from hashlib import sha256
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean"
BASE = runpy.run_path(str(LEAN / "angular-interlacing/check.py"))
ROOT = "IntermediateOriginalWindow"
CHECKED = {
    ROOT, "IntermediateRankSuppression", "IntermediateWindowRatios", "IntermediateRatioConstant",
    "IntermediateRankDecay", "IntermediateSignedWindow", "IntermediateTailSums",
    "IntermediateCharges", "IntermediateRowAlgebra", "IntermediateCoefficientWeights",
}
FINAL = "RepositoryQuotientAudit.original_intermediate_signed_window"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", nargs="?", type=Path)
    parser.add_argument("--retained-imports", type=Path)
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--ordered", action="store_true", help="also check ordering and the integer seam")
    args = parser.parse_args()
    root = "IntermediateOrderedExterior" if args.ordered else ROOT
    checked = CHECKED | {"IntermediateScaleOrder", root, "LowAspectOriginalBudget",
                         "LowAspectIncrementBudget", "LowAspectRowBudget", "LowAspectRelativeStep",
                         "IntermediateFarColor", "IntermediateBinomialPeak", "OriginalIntermediateGridPeak",
                         "OriginalIntermediateStep"} if args.ordered else CHECKED
    final = "RepositoryQuotientAudit.original_intermediate_exterior_roots_from_two" if args.ordered else FINAL
    ordered, frozen = BASE["plan"](root, checked)
    if args.plan:
        for module, (source, data) in ordered.items():
            print(f"{module} {source.relative_to(BASE['REPO'])} {sha256(data).hexdigest()}")
        print("Frozen imports:", " ".join(sorted(frozen)))
        return
    if args.project is None:
        parser.error("a fresh project directory is required unless --plan is given")
    project = args.project.resolve()
    archive = args.retained_imports.resolve(strict=True) if args.retained_imports else None
    common = runpy.run_path(str(LEAN / "common-pin/check.py"))
    BASE["start"](project, archive, common)
    BASE["compile_closure"](project, ordered, frozen, new=checked, final=final, strict=True)


if __name__ == "__main__":
    main()
