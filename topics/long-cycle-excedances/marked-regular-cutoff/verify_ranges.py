"""Apply generated slab certificates in an already built original-interlacing project."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
GROUPS = {
    "upper": (190,193,None,None,[]),
    "higher": (187, 190, "HigherPhysicalSlabs", None, ["higher_occupation_certificate"]),
    "early": (0, 5, "OccupationEarlySlabs", "OriginalEarlyOccupationRanges", ["early_occupation_certificate"]),
    "adaptive": (155, 169, "OccupationAdaptiveRanges", "OriginalAdaptiveOccupationRange",
                 ["adaptive_occupation_certificate"]),
    "physical": (169, 187, "OccupationPhysicalSlabs", "OriginalPhysicalOccupationRange",
                 ["physical_occupation_certificate"]),
    "whole": (0, 19, "OccupationWholeBandSlabs", "OriginalWholeOccupationRanges",
              ["boundary_certificate", "three_four_certificate", "large_cutoff_certificate"]),
    "cutoff200": (146, 155, "OccupationCutoff200Slabs", "OriginalCutoff200OccupationRange",
                  ["cutoff_200_certificate"]),
    "high": (19, 146, "OccupationHighAngleSlabs", "OriginalHighAngleOccupationRange",
             ["high_angle_certificate"]),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=GROUPS)
    parser.add_argument("project", type=Path, help="same project already checked by verify_lean.py")
    parser.add_argument("--arithmetic-tree", type=Path, default=HERE / "arithmetic",
                        help="directory containing the pinned slab checker and generator")
    parser.add_argument("--bundle", type=Path, help="row objects from the cited successful arithmetic build")
    parser.add_argument("--only",type=int,nargs="+",help="check just these numeric rows for a cutoff-specific join")
    parser.add_argument("--split-from", type=int, help="first row checked using separate pole equalities")
    args = parser.parse_args()
    project = args.project.resolve()
    objects = project / ".lake/build/lib/lean"
    if not (objects / "OriginalOccupationPhaseWindow.olean").is_file():
        parser.error("first build the analytic transfer with verify_lean.py")
    common = runpy.run_path(str(HERE.parent / "lean/common-pin/check.py"))
    arithmetic = args.arithmetic_tree.resolve()
    if not (arithmetic / "OccupationDispatch.lean").is_file():
        parser.error("supply the slab-dispatch development from research PR #418 with --arithmetic-tree")
    arith = runpy.run_path(str(arithmetic / "check.py"))
    run = common["run"]
    version = run(project, "lean", "--version", capture=True)
    revision = run(project, "git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD", capture=True).strip()
    if common["COMPILER"] not in version or revision != common["MATHLIB"]:
        raise ValueError("Unexpected Lean or mathlib version")
    print(version.strip(), revision, flush=True)
    prefix = arith["PREFIX"]

    def compile_module(name, declarations, namespace=prefix):
        arith["checked_compile"](project, name, [f"{namespace}.{decl}" for decl in declarations], common, objects)

    first, stop, selector, endpoint, declarations = GROUPS[args.group]
    required = list(range(first,stop)) if args.only is None else sorted(set(args.only))
    if not required or not set(required) <= set(range(first,stop)):
        parser.error(f"The {args.group} group uses rows {first} through {stop-1}")
    fixture = HERE / "occupancy-results.json"
    if sha256(fixture.read_bytes()).hexdigest() != arith["FIXTURE_SHA"]:
        raise ValueError("Unexpected original occupation table")
    command = [sys.executable, "-B", str(arithmetic / "generate.py"), str(fixture), str(project),
               "--start", str(first), "--stop", str(stop), "--cached"]
    if args.group not in ("early", "adaptive", "physical", "higher", "upper"):
        command += ["--dispatch", args.group]
    if args.split_from is not None:
        command += ["--split-from", str(args.split_from)]
    if args.group == "cutoff200":
        extra = HERE / "occupancy-200-results.json"
        if sha256(extra.read_bytes()).hexdigest() != arith["SUPPLEMENT_SHA"]:
            raise ValueError("Unexpected supplemental occupation table")
        command += ["--supplemental", str(extra)]
    if args.group == "physical":
        extra = HERE / "occupancy-physical-results.json"
        if sha256(extra.read_bytes()).hexdigest() != "18b0876a3df498d28fd81e9f98024e48ee32abc63c7b7a6193948c17abc6b0eb":
            raise ValueError("Unexpected physical occupation table")
        command += ["--physical", str(extra)]
    if args.group in ("adaptive","higher","upper"):
        if args.group == "adaptive":
            table = HERE / "occupancy-adaptive-results.json"
            digest = "2d404e0c8c0a5ea4527b77fee01e36ea0a6aa3730a7aacb522f7be96ff5f2b27"
        elif args.group == "upper":
            table = arithmetic / "occupancy-physical-upper-results.json"
            digest = "d798cc8563cf531dc6c66bb319e65f1e7d1f261878da79d53acd3089337b7604"
        else:
            table = arithmetic / "occupancy-physical-higher-results.json"
            digest = "87117da43e7f025c998b00ae6c189ab43ebf83a7a309622d267f499a63228d84"
        data = table.read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"Unexpected certificate table {table}")
        rows = json.loads(data)["slabs"]
        if len(rows) != stop-first:
            raise ValueError("Unexpected number of aspect-dependent slabs")
        emit = runpy.run_path(str(arithmetic / "generate.py"))["emit"]
        for i, row in enumerate(rows, start=first):
            if i not in required:
                continue
            if args.split_from is not None and args.split_from <= i:
                emit(i, row, project, cached=True, split=True)
            else:
                emit(i, row, project, cached=True)
    else:
        subprocess.run(command, cwd=project, check=True)
    helpers = [("OccupationFastArithmetic", ["cachedCosts_eq", "certificateOfCachedChecks"])]
    if args.split_from is not None:
        helpers.append(("OccupationSplitArithmetic", ["certificateOfSplitChecks"]))
    helpers.append(("OccupationDispatch", ["boundary_of_check", "three_four_of_check", "band_of_check", "high_angle_of_check"]))
    for module, proofs in helpers:
        shutil.copyfile(arithmetic / f"{module}.lean", project / f"{module}.lean")
        compile_module(module, proofs)
    for i in required:
        name = f"OccupationSlab{i:03d}"
        if args.bundle:
            arith["reuse_object"](project, objects, name, args.bundle.resolve())
            run(project, "lake", "env", "leanchecker", "--verbose", name)
        else:
            compile_module(name, [f"Row{i:03d}.certificate"])
    if args.only is not None or selector is None:
        return
    if args.group in ("early", "adaptive", "physical", "higher"):
        shutil.copyfile(HERE / f"{selector}.lean", project / f"{selector}.lean")
    compile_module(selector, declarations)
    if endpoint is None:
        return
    source = HERE / f"{endpoint}.lean"
    shutil.copyfile(source, project / source.name)
    proofs = [s.removeprefix("#print axioms ") for s in source.read_text().splitlines() if s.startswith("#print axioms ")]
    compile_module(endpoint, proofs, "RepositoryQuotientAudit")


if __name__ == "__main__":
    main()
