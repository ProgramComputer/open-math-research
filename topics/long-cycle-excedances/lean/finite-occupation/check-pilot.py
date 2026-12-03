"""Replay checked physical entrances and the corresponding exact early windows."""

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
    "OccupationRow",
    "OriginalPhaseTail",
    "OriginalSmallOccupationPhaseTail",
    "FinitePrefixPhaseWindows",
    "FinitePrefixIntervalArithmetic",
    "FinitePrefixIntervalSound",
}
PREFIX = "OpenMathResearch.LongCycleExcedances.OccupationCertificate"


def proof_plan():
    marked = runpy.run_path(str(OCCUPATION / "verify_lean.py"))
    wide = marked["AUDIT"]
    base = wide["BASE"]
    standard_dirs = (*base["SOURCE_DIRS"], *(p for p in sorted(LEAN.glob("fourier-*")) if p.is_dir()))
    paths = (HERE, OCCUPATION, OCCUPATION / "arithmetic", LEAN / "all-sizes-high-cutoff",
             LEAN / "finite-halfaxis", LEAN / "finite-halfaxis-block", LEAN / "finite-two-cycle-prefix",
             LEAN / "compact-rows", OCCUPATION.parent / "small-row-windows",
             OCCUPATION.parent / "finite-increment-grid",
             OCCUPATION.parent / "finite-suppression", OCCUPATION.parent / "weighted-cycle-bound",
             *standard_dirs)
    paths = tuple(dict.fromkeys(paths))
    ordered, frozen = {}, set()
    for root in ("OriginalSmallOccupationPhaseTail", "FinitePrefixPhaseWindows", "ExactInsertionTable"):
        modules, imports = base["plan"](root, set(), paths)
        ordered.update(modules)
        frozen.update(imports)
    wide["apply_fourier_ports"](ordered)
    return marked, base, ordered, frozen


def prepare(project, arithmetic, retained_imports, verified_upstream, plan):
    marked, base, ordered, frozen = plan
    common = runpy.run_path(str(LEAN / "common-pin/check.py"))
    base["start"](project, retained_imports, common)
    if verified_upstream:
        marked["restore_upstream"](project, verified_upstream.resolve(strict=True))
    base["compile_closure"](
        project, ordered, frozen, new=PROOFS, final="RepositoryQuotientAudit.original_interlacing_of_phase_tail",
        strict=True, reuse=bool(verified_upstream),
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

    return checked, run, objects


def scalar_source(project, arithmetic, i, row):
    emit = runpy.run_path(str(arithmetic / "generate.py"))["emit"]
    emit(900+i, row, project, cached=True, split=True)
    module = f"OccupationSlab{900+i:03d}"
    return module, f"{PREFIX}.Row{900+i:03d}.certificate"


def check_cutoff(project, roster_file, cutoff, sizes, checked, run, objects):
    windows = project / f"windows-k{cutoff}.json"
    subprocess.run([sys.executable, "-B", str(HERE / "generate-windows.py"), str(roster_file),
                    str(windows), "--cutoff", str(cutoff), *[arg for n in sizes for arg in ("--size", str(n))]], check=True)
    subprocess.run([sys.executable, "-B", str(HERE / "generate-lean.py"), str(windows), str(project), "--roster", str(roster_file)], check=True)
    module = f"FiniteOccupationDataK{cutoff}"
    source = project / (module+".lean")
    print(module, "source-sha256="+sha256(source.read_bytes()).hexdigest(), flush=True)
    run(project, "lake", "env", "lean", "-DwarningAsError=true", "-o",
        str(objects / (module+".olean")), str(source))
    run(project, "lake", "env", "leanchecker", "--verbose", module)
    print(f"kernel_replay_exit=0 {module}", flush=True)
    ns = f"RepositoryQuotientAudit.FiniteOccupationCutoff{cutoff}"
    checked(f"FiniteOccupationCutoff{cutoff}",
            [f"{ns}.original_pair_{n}" for n in sizes] + [f"{ns}.original_pairs"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("--arithmetic-tree", type=Path)
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--cutoff", type=int, default=37)
    choices = parser.add_mutually_exclusive_group()
    choices.add_argument("--size", type=int, action="append")
    choices.add_argument("--whole", action="store_true")
    parser.add_argument("--fixture", type=Path, default=HERE)
    parser.add_argument("--scalar-bundle", type=Path, help="scalar sources and objects from an audited run")
    parser.add_argument("--retained-imports", type=Path)
    parser.add_argument("--verified-upstream", type=Path)
    args = parser.parse_args()
    project = args.project.resolve()
    plan = proof_plan()
    if args.plan:
        print("Original dependency modules",len(plan[2]),"frozen imports",len(plan[3]))
        return
    if args.arithmetic_tree is None:
        parser.error("--arithmetic-tree is required to compile the pilot")
    arithmetic = args.arithmetic_tree.resolve(strict=True)
    roster = args.fixture / "phase-entrances.json"
    inputs = json.loads(roster.read_text())
    cutoff = args.cutoff
    available = {n for k,n,*_ in inputs if k==cutoff}
    sizes = sorted(available if args.whole else (args.size or (143,144,192)))
    if not sizes or not set(sizes) <= available:
        parser.error(f"Cannot verify the requested old sizes at cutoff {cutoff}")
    checked, run, objects = prepare(project, arithmetic, args.retained_imports, args.verified_upstream, plan)
    selected = sorted({i for k,n,_,_,i in inputs if k==cutoff and n in sizes})
    slabs = json.loads((args.fixture / "slabs.json").read_text())["slabs"]
    cached = {}
    if args.scalar_bundle:
        manifest = args.scalar_bundle / "hashes.txt"
        for line in manifest.read_text().splitlines():
            value, key = line.split()
            if key in cached:
                raise ValueError(f"Repeated scalar receipt for {key}")
            cached[key] = value
    for i in selected:
        module, decl = scalar_source(project, arithmetic, i, slabs[i])
        source, obj = module+".lean", module+".olean"
        if source in cached and obj in cached:
            for filename in (source,obj):
                artifact = args.scalar_bundle / filename
                if sha256(artifact.read_bytes()).hexdigest() != cached[filename]:
                    raise ValueError(f"Different cached scalar bytes in {artifact}")
            if (args.scalar_bundle/source).read_bytes() != (project/source).read_bytes():
                raise ValueError(f"Different staged scalar source for {module}")
            shutil.copyfile(args.scalar_bundle/obj, objects/obj)
            print(f"Authenticated checked scalar {module} {cached[source]} {cached[obj]}",flush=True)
        else:
            checked(module, [decl])
    check_cutoff(project,roster,cutoff,sizes,checked,run,objects)


if __name__ == "__main__":
    main()
