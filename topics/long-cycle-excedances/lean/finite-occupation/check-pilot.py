"""Replay the checked physical entrance and early windows at cutoff 37."""

import argparse
from hashlib import sha256
from pathlib import Path
import json
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
OCCUPATION = HERE.parents[1] / "marked-regular-cutoff"
PROOFS = {
    "OriginalPhaseTail",
    "OriginalSmallOccupationPhaseTail",
    "FinitePrefixPhaseWindows",
    "FinitePrefixIntervalArithmetic",
    "FinitePrefixIntervalSound",
}
PREFIX = "OpenMathResearch.LongCycleExcedances.OccupationCertificate"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("--arithmetic-tree", type=Path)
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--cutoff", type=int, default=37)
    choices = parser.add_mutually_exclusive_group()
    choices.add_argument("--size", type=int, action="append")
    choices.add_argument("--whole", action="store_true")
    parser.add_argument("--retained-imports", type=Path)
    parser.add_argument("--verified-upstream", type=Path)
    args = parser.parse_args()
    project = args.project.resolve()
    marked = runpy.run_path(str(OCCUPATION / "verify_lean.py"))
    wide = marked["AUDIT"]
    base = wide["BASE"]
    common = runpy.run_path(str(LEAN / "common-pin/check.py"))
    standard_dirs = (*base["SOURCE_DIRS"], *(p for p in sorted(LEAN.glob("fourier-*")) if p.is_dir()))
    paths = (HERE, OCCUPATION, OCCUPATION / "arithmetic", LEAN / "all-sizes-high-cutoff",
             LEAN / "finite-halfaxis", LEAN / "finite-halfaxis-block", LEAN / "finite-two-cycle-prefix",
             LEAN / "compact-rows", OCCUPATION.parent / "small-row-windows",
             OCCUPATION.parent / "finite-increment-grid",
             OCCUPATION.parent / "finite-suppression", OCCUPATION.parent / "weighted-cycle-bound",
             *[p for p in standard_dirs if p not in (LEAN / "finite-halfaxis", LEAN / "all-sizes-high-cutoff")])
    paths = tuple(dict.fromkeys(paths))
    ordered, frozen = {}, set()
    for root in ("OriginalSmallOccupationPhaseTail", "FinitePrefixPhaseWindows", "ExactInsertionTable"):
        modules, imports = base["plan"](root, set(), paths)
        ordered.update(modules)
        frozen.update(imports)
    wide["apply_fourier_ports"](ordered)
    if args.plan:
        print("Original dependency modules",len(ordered),"frozen imports",len(frozen))
        return
    if args.arithmetic_tree is None:
        parser.error("--arithmetic-tree is required to compile the pilot")
    arithmetic = args.arithmetic_tree.resolve(strict=True)

    base["start"](project, args.retained_imports, common)
    if args.verified_upstream:
        marked["restore_upstream"](project, args.verified_upstream.resolve(strict=True))
    base["compile_closure"](
        project, ordered, frozen, new=PROOFS, final="RepositoryQuotientAudit.original_interlacing_of_phase_tail",
        strict=True, reuse=bool(args.verified_upstream),
    )
    arith = runpy.run_path(str(arithmetic / "check.py"))
    run = common["run"]
    objects = project / ".lake/build/lib/lean"

    def checked(module, declarations):
        try:
            arith["checked_compile"](project, module, declarations, common, objects)
        except subprocess.CalledProcessError as error:
            print(error.stdout or "", end="", flush=True)
            print(error.stderr or "", end="", flush=True)
            raise

    for module, declarations in [
        ("OccupationFastArithmetic", ["cachedCosts_eq", "certificateOfCachedChecks"]),
        ("OccupationSplitArithmetic", ["certificateOfSplitChecks"]),
    ]:
        shutil.copyfile(arithmetic / (module+".lean"), project / (module+".lean"))
        for declaration in declarations:
            if f"#print axioms {declaration}" not in (project / (module+".lean")).read_text():
                raise ValueError(f"Missing axiom audit for {module}.{declaration}")
        checked(module, [f"{PREFIX}.{d}" for d in declarations])

    inputs = json.loads((HERE / "phase-entrances.json").read_text())
    cutoff = args.cutoff
    available = {n for k,n,*_ in inputs if k==cutoff}
    sizes = sorted(available if args.whole else (args.size or (143,144,192)))
    if not sizes or not set(sizes) <= available:
        parser.error(f"Cannot verify the requested old sizes at cutoff {cutoff}")
    selected = sorted({i for k,n,_,_,i in inputs if k==cutoff and n in sizes})
    slabs = json.loads((HERE / "slabs.json").read_text())["slabs"]
    emit = runpy.run_path(str(arithmetic / "generate.py"))["emit"]
    for i in selected:
        emit(900+i, slabs[i], project, cached=True, split=True)
        checked(f"OccupationSlab{900+i:03d}", [f"{PREFIX}.Row{900+i:03d}.certificate"])

    windows = project / "pilot-windows.json"
    subprocess.run([sys.executable, "-B", str(HERE / "generate-windows.py"), str(HERE / "phase-entrances.json"),
                    str(windows), "--cutoff", str(cutoff), *[arg for n in sizes for arg in ("--size", str(n))]], check=True)
    subprocess.run([sys.executable, "-B", str(HERE / "generate-lean.py"), str(windows), str(project)], check=True)
    module = f"FiniteOccupationDataK{cutoff}"
    source = project / (module+".lean")
    print(module, "source-sha256="+sha256(source.read_bytes()).hexdigest(), flush=True)
    run(project, "lake", "env", "lean", "-DwarningAsError=true", "-o",
        str(objects / (module+".olean")), str(source))
    run(project, "lake", "env", "leanchecker", "--verbose", module)
    ns = f"RepositoryQuotientAudit.FiniteOccupationCutoff{cutoff}"
    checked(f"FiniteOccupationCutoff{cutoff}",
            [f"{ns}.original_pair_{n}" for n in sizes] + [f"{ns}.original_pairs"])


if __name__ == "__main__":
    main()
