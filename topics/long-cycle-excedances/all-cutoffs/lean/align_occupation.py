"""Rebuild every dependent proof after generalizing the common slab predicate."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import json
from pathlib import Path
import runpy
import subprocess

from assemble import ROOTS, TOPIC
from pack_modules import imports, pack
from restore_modules import fetch, restore_bundle

GENERALIZED = ("OccupationRow", "OccupationHead", "OccupationInstance",
               "OccupationOmittedRow", "OccupationPrincipal", "OccupationSlabOmitted",
               "OccupationSlabTable", "OccupationCertificate")


def rebuild(project, initial, jobs):
    sources = {p.stem: p for p in project.glob("*.lean")}
    deps = {name: set(imports(p.read_bytes())) & sources.keys() for name, p in sources.items()}
    affected = set(initial)
    for name in TopologicalSorter(deps).static_order():
        if deps[name] & affected:
            affected.add(name)
    if not affected:
        raise ValueError("No dependencies selected for rebuild")
    objects = project / ".lake/build/lib/lean"
    for name in affected:
        (objects / (name + ".olean")).unlink()
    print(f"Recompiling {len(affected)} modules from {sorted(initial)}", flush=True)

    def compile_one(name):
        obj = objects / (name + ".olean")
        print("Compiling", name, flush=True)
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                        "-o", str(obj), sources[name].name], cwd=project, check=True)

    plan = TopologicalSorter({name: deps[name] & affected for name in affected})
    plan.prepare()
    with ThreadPoolExecutor(jobs) as pool:
        while plan.is_active():
            ready = sorted(plan.get_ready())
            list(pool.map(compile_one, ready))
            plan.done(*ready)
    return affected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inventory", type=Path)
    parser.add_argument("key", choices=["physical", "outer", "projection"])
    parser.add_argument("generalized", type=Path)
    parser.add_argument("project", type=Path)
    args = parser.parse_args()
    key = args.key
    project = args.project.resolve()
    project.mkdir(parents=True)
    common = runpy.run_path(str(TOPIC / "lean/common-pin/check.py"))
    common["prepare"](project)
    run = common["run"]
    if common["COMPILER"] not in run(project, "lean", "--version", capture=True):
        raise ValueError("Incorrect compiler")
    run(project, "lake", "exe", "cache", "get")
    rev = run(project, "git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD", capture=True).strip()
    if rev != common["MATHLIB"]:
        raise ValueError(f"Incorrect mathlib revision {rev}")
    record = json.loads(args.inventory.read_text())[key]
    archive = fetch(project.parent, record)
    restore_bundle(project, archive, record["member"], ROOTS[key])
    changed = set()
    for name in GENERALIZED:
        target = project / (name + ".lean")
        if not target.exists():
            raise ValueError(f"Expected {target}")
        folder = args.generalized / "arithmetic" if name == "OccupationCertificate" else args.generalized
        updated = (folder / target.name).read_bytes()
        if imports(updated) != imports(target.read_bytes()):
            raise ValueError(f"Unexpected import change for {name}")
        if target.read_bytes() != updated:
            target.write_bytes(updated)
            changed.add(name)
    affected = rebuild(project, changed, 2)
    for root in sorted(ROOTS[key] & affected):
        run(project, "lake", "env", "leanchecker", "--verbose", root)
        print("kernel_replay_exit=0", root, flush=True)
    pack(project, ROOTS[key], [], project.parent / f"{key}-aligned.tar.gz")


if __name__ == "__main__":
    main()
