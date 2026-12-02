"""Rebuild the two contours, their logarithmic trace and the coefficient envelopes."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2] / "lean"
WIDE = runpy.run_path(str(LEAN / "fourier-wide-interlacing/check.py"))
BASE = WIDE["BASE"]
ROOTS = {
    "IntermediateLatticeBound": {"IntermediatePolePrefix", "IntermediatePoleRectangle",
                                 "IntermediatePoleHeights", "IntermediateLatticeBound"},
    "IntermediateFrequencyBound": {"IntermediatePoissonTail", "IntermediateMomentBound", "IntermediateFrequencyBound"},
    "IntermediateCircleNumerator": {"IntermediateTwoCircles", "IntermediateCircleNumerator"},
}
FINAL = "OpenMathResearch.LongCycleExcedances.intermediate_numerator_lattice_box"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", nargs="?", type=Path)
    parser.add_argument("--retained-imports", type=Path)
    parser.add_argument("--plan", action="store_true")
    args = parser.parse_args()
    directories = (HERE, *BASE["SOURCE_DIRS"], LEAN / "fourier-circle")
    ordered, frozen, checked = {}, set(), set()
    for root, new in ROOTS.items():
        order, upstream = BASE["plan"](root, new, directories)
        ordered.update(order)
        frozen.update(upstream)
        checked.update(new)
    WIDE["apply_fourier_ports"](ordered)
    if args.plan:
        print("Repository modules:", " ".join(ordered))
        print("Supplying modules:", " ".join(sorted(frozen)))
        return
    if args.project is None:
        parser.error("supply a fresh output directory")
    project = args.project.resolve()
    archive = args.retained_imports.resolve(strict=True) if args.retained_imports else None
    common = runpy.run_path(str(LEAN / "common-pin/check.py"))
    BASE["start"](project, archive, common)
    BASE["compile_closure"](project, ordered, frozen, new=checked, final=FINAL, strict=True)


if __name__ == "__main__":
    main()
