"""Assemble the universal outer ranges in a project checked by verify_ranges.py."""

import argparse
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
TOPIC = HERE.parent
LEAN = TOPIC/"lean"
CIRCLES = TOPIC/"aspect-20/middle/two-circles"
RANGES = runpy.run_path(str(CIRCLES/"check-original.py"))
FIRST = runpy.run_path(str(LEAN/"all-sizes-high-cutoff/check.py"))
BASE = RANGES["BASE"]
ROOT = "OriginalOuterOccupation"
NEEDED = {"OriginalEarlyOccupationRanges","OriginalAdaptiveOccupationRange","OccupationAdaptiveRanges"}
GENERATED = {"RationalAmplitudeAllHeights","Aspect18AllHeights","FirstSplitFinite"}


def plan():
    directories = (HERE, TOPIC/"aspect-18", CIRCLES, CIRCLES.parent/"centered", CIRCLES.parent/"minor-residues",
                   TOPIC/"aspect-20/high-exterior", TOPIC/"small-row-windows", TOPIC/"finite-suppression",
                   TOPIC/"finite-increment-grid", TOPIC/"weighted-cycle-bound", LEAN/"two-cycle-determinant",
                   LEAN/"finite-halfaxis", LEAN/"all-large-sizes", LEAN/"early-first-split",
                   LEAN/"small-aspect-interlacing", LEAN/"early-sector", *BASE["SOURCE_DIRS"],
                   *(p for p in sorted(LEAN.glob("fourier-*")) if p.is_dir()))
    supplied = GENERATED | NEEDED
    # The height generators themselves import the tracked amplitude selector.
    helpers, upstream = BASE["plan"]("RationalAmplitudeSelection",set(),directories,supplied)
    modules, frozen = BASE["plan"](ROOT,{ROOT},directories,supplied)
    ordered = {**helpers,**modules}
    RANGES["WIDE"]["apply_fourier_ports"](ordered)
    return ordered, upstream | frozen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project",type=Path,nargs="?",help="project containing the checked early and adaptive theorems")
    parser.add_argument("--plan",action="store_true")
    parser.add_argument("--jobs",type=int,default=2)
    args = parser.parse_args()
    ordered,frozen = plan()
    blocked = set(GENERATED)
    front = {}
    for name,item in ordered.items():
        if blocked.intersection(BASE["imports"](item[1])):
            blocked.add(name)
        else:
            front[name] = item
    if args.plan:
        print("Required checked range modules:",*sorted(NEEDED))
        print("Before generated inputs:",*front)
        print("After generated inputs:",*(name for name in ordered if name not in front))
        print("Total tracked modules:",len(ordered))
        return
    if not args.project or args.jobs < 1:
        parser.error("Supply a checked project and a positive job count")
    project = args.project.resolve()
    objects = project/".lake/build/lib/lean"
    for module in NEEDED:
        if not (objects/f"{module}.olean").is_file():
            raise ValueError(f"Missing {module}; first run verify_ranges.py early and adaptive")
    common = runpy.run_path(str(LEAN/"common-pin/check.py"))
    BASE["compile_closure"](project,front,frozen,new={"OccupationAllAdaptiveAngles"},
                            final="OpenMathResearch.LongCycleExcedances.OccupationCertificate.adaptiveRegion_above_223",
                            reuse=True,strict=True)
    FIRST["first_split_objects"](project,common)
    RANGES["compile_generated"](project,common,args.jobs)
    (project/"generated-amplitude").rename(project/"generated-outer-aspect20")
    RANGES["compile_generated"](project,common,args.jobs,generated_root="Aspect18AllHeights",
                                generators=((TOPIC/"aspect-18/generate_amplitude.py",()),))
    (project/"generated-amplitude").rename(project/"generated-outer-aspect18")
    BASE["compile_closure"](project,ordered,frozen,new={ROOT},strict=True,reuse=True,
                            final="RepositoryQuotientAudit.literal_all_sizes_outer_occupation")


if __name__ == "__main__":
    main()
