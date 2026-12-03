"""Check the finite occupation cohorts in scalar, cutoff and aggregate stages."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PILOT = runpy.run_path(str(HERE / "check-pilot.py"))
PLANNER = runpy.run_path(str(HERE / "plan-campaign.py"))


def digest(filename):
    return sha256(filename.read_bytes()).hexdigest()


def save_outputs(project, objects, destination, modules):
    if not modules:
        raise ValueError("A proof lane must contain at least one checked module")
    destination.mkdir(parents=True,exist_ok=False)
    manifest = {}
    for name in sorted(modules):
        for source in (project / (name+".lean"), objects / (name+".olean")):
            target = destination/source.name
            shutil.copyfile(source,target)
            manifest[source.name] = digest(target)
    (destination/"manifest.json").write_text(json.dumps(manifest,sort_keys=True,indent=2)+"\n")


def recover_outputs(directory, project, objects, expected, nslots, stem):
    recovered = set()
    for lane in range(nslots):
        folder = directory / f"{stem}-{lane}"
        manifest = json.loads((folder/"manifest.json").read_text())
        names = {k.removesuffix(".olean") for k in manifest if k.endswith(".olean")}
        expected_names = {entry for name in names for entry in (name+".lean",name+".olean")}
        actual_names = {p.name for p in folder.iterdir()}
        if (set(manifest)!=expected_names or actual_names!=expected_names|{"manifest.json"}
                or names & recovered or names-set(expected)):
            raise ValueError(f"Unexpected module inventory in {folder}")
        for name in sorted(names):
            source = folder/(name+".lean")
            obj = folder/(name+".olean")
            if source.read_bytes()!=expected[name] or digest(source)!=manifest[source.name] or digest(obj)!=manifest[obj.name]:
                raise ValueError(f"Source or object authentication failed for {name}")
            (project/source.name).write_bytes(source.read_bytes())
            (objects/obj.name).write_bytes(obj.read_bytes())
            print(f"Authenticated {name} {manifest[source.name]} {manifest[obj.name]}",flush=True)
        recovered.update(names)
    if recovered!=set(expected):
        raise ValueError(f"Missing or duplicated modules after staging {stem}")


def generated_sources(project, roster):
    windows = project/"final-windows.json"
    output = project/"regenerated-lean"
    source = str(roster)
    subprocess.run([sys.executable,"-B",str(HERE/"generate-windows.py"),source,str(windows)],check=True)
    subprocess.run([sys.executable,"-B",str(HERE/"generate-lean.py"),str(windows),str(output),
                    "--roster",source],check=True)
    return {p.stem:p.read_bytes() for p in output.glob("*.lean")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project",type=Path)
    parser.add_argument("evidence",type=Path)
    parser.add_argument("--arithmetic-tree",type=Path,required=True)
    parser.add_argument("--retained-imports",type=Path)
    parser.add_argument("--verified-upstream",type=Path)
    parser.add_argument("--scalar-lanes",type=int,default=4)
    parser.add_argument("--include-tiny",action="store_true")
    parser.add_argument("--prior-proofs",type=Path,help="pinned original proof artifacts for the smaller already checked ranges")
    parser.add_argument("--cutoff-lanes",type=int,default=8)
    stage = parser.add_mutually_exclusive_group(required=True)
    stage.add_argument("--scalar-lane",type=int)
    stage.add_argument("--cutoff-lane",type=int)
    stage.add_argument("--join",action="store_true")
    args = parser.parse_args()

    slabs,pairs = PLANNER["build_roster"](args.include_tiny)
    lanes = PLANNER["cutoff_lanes"](pairs,args.cutoff_lanes)
    scalar_ids = sorted({i for _,_,_,_,i in pairs})
    scalar_plan = PLANNER["scalar_lanes"](slabs,pairs,args.scalar_lanes)
    if (not 1<=args.scalar_lanes<=len(scalar_ids) or
        (args.scalar_lane is not None and not 0<=args.scalar_lane<args.scalar_lanes) or
        (args.cutoff_lane is not None and not 0<=args.cutoff_lane<args.cutoff_lanes)):
        parser.error("Unexpected scalar or cutoff lane index")
    project = args.project.resolve()
    arithmetic = args.arithmetic_tree.resolve(strict=True)
    (checked,run,objects) = PILOT["prepare"](project,arithmetic,args.retained_imports,args.verified_upstream,
                                             PILOT["proof_plan"]())
    fixture = project/"phase-entrances.json"
    PLANNER["write_json"](fixture,pairs)

    def build_scalars(selected):
        for index in selected:
            name, theorem = PILOT["scalar_source"](project,arithmetic,index,slabs[index])
            yield name,theorem

    if args.scalar_lane is not None:
        modules = []
        for name,theorem in build_scalars(scalar_plan[args.scalar_lane][0]):
            checked(name,[theorem])
            modules.append(name)
        save_outputs(project,objects,args.evidence/f"scalar-{args.scalar_lane}",modules)
        return

    expected = {name:(project/(name+".lean")).read_bytes() for name,_ in build_scalars(scalar_ids)}
    recover_outputs(args.evidence,project,objects,expected,args.scalar_lanes,"scalar")
    if args.cutoff_lane is not None:
        cutoffs = lanes[args.cutoff_lane][0]
        modules, checked_pairs = [],0
        for k in cutoffs:
            sizes = [n for cutoff,n,*_ in pairs if cutoff==k]
            PILOT["check_cutoff"](project,fixture,k,sizes,checked,run,objects)
            modules.extend([f"FiniteOccupationCutoff{k}",f"FiniteOccupationDataK{k}"])
            checked_pairs += len(sizes)
        save_outputs(project,objects,args.evidence/f"cutoff-{args.cutoff_lane}",modules)
        print(f"PASS {checked_pairs} original pairs in cutoff lane {args.cutoff_lane}",flush=True)
        return

    expected = generated_sources(project,fixture)
    recover_outputs(args.evidence,project,objects,expected,args.cutoff_lanes,"cutoff")
    name = "FiniteOccupationRange"
    (project/(name+".lean")).write_text(PLANNER["aggregate"](pairs))
    statements = PLANNER["BASE_THEOREMS"]+(PLANNER["TINY_THEOREMS"] if args.include_tiny else ())
    checked(name,["RepositoryQuotientAudit."+theorem for theorem in statements])
    if args.include_tiny:
        name = "OriginalFiniteScopeCover"
        shutil.copyfile(HERE/(name+".lean"),project/(name+".lean"))
        checked(name,["RepositoryQuotientAudit.original_finite_scope_cover"])
        if args.prior_proofs:
            previous = runpy.run_path(str(HERE/"check-previous.py"))
            previous["complete"](project,args.prior_proofs,checked,objects,PILOT["proof_plan"]()[1])
            save_outputs(project,objects,args.evidence/"short-final",
                ["FiniteOccupationRange", "OriginalFiniteScopeCover", "OriginalFiniteCoverDispatch",
                 "OriginalShortComplete", "FiniteResidualRange", "FiniteTwoCycleRange", "LowerTwoCycleRange"])
    print(f"PASS {len(pairs)} original adjacent pairs",flush=True)


if __name__ == "__main__":
    main()
