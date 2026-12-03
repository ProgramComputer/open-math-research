"""Rebuild one cutoff's surviving signed gaps and join them to the original root theorem."""

import argparse
from hashlib import sha256
from zipfile import ZipFile
from pathlib import Path
import json
import runpy
from tempfile import TemporaryDirectory

import check_high_physical_windows as high_windows
from check_physical_phases import entrances
from generate_physical_join import write
from generate_physical_windows import GEN, HERE, WIDTH, WIDTH_CHOICES, selected_archive


def restore_signs(project, generated, archive_path, digest, run):
    """Use only exact source matches from a pinned, previously replayed sign build."""
    raw = archive_path.read_bytes()
    if sha256(raw).hexdigest() != digest:
        raise ValueError("The signed proof archive has an unexpected digest")
    plan = json.loads((generated / "plan.json").read_text())
    terminal = plan[-1][0]
    objects = project / ".lake/build/lib/lean"
    with ZipFile(archive_path) as bundle:
        entries = bundle.namelist()
        anchors = [name for name in entries if name.endswith("/" + terminal + ".olean")]
        if len(anchors) != 1:
            raise ValueError("Expected exactly one signed cutoff in the archive")
        folder = anchors[0].rsplit("/",1)[0] + "/"
        manifest = {}
        for line in bundle.read(folder+"object-hashes.txt").decode().splitlines():
            value,name = line.split()
            if name in manifest:
                raise ValueError(f"Duplicate archived object {name}")
            manifest[name] = value
        if set(manifest) != {module+".olean" for module,_ in plan}:
            raise ValueError("The archived module inventory differs from the regenerated plan")
        for module,_ in plan:
            source = generated/(module+".lean")
            if bundle.read(folder+source.name) != source.read_bytes():
                raise ValueError(f"Different archived source for {module}")
            name = module+".olean"
            binary = bundle.read(folder+name)
            if sha256(binary).hexdigest() != manifest[name]:
                raise ValueError(f"Different archived proof object for {module}")
            (project/source.name).write_bytes(source.read_bytes())
            (objects/name).write_bytes(binary)
    run(project,"lake","env","leanchecker","--verbose",terminal)
    print(f"Authenticated {len(plan)} signed modules and replayed {terminal}",flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cutoff", type=int)
    parser.add_argument("project", type=Path, help="the project checked by verify_ranges.py physical")
    parser.add_argument("--higher",action="store_true",help="join the newly constructed size-1000-to-1399 windows")
    parser.add_argument("--signed-zip",type=Path,help="proof archive from a successful cutoff or lane")
    parser.add_argument("--signed-sha256",help="SHA-256 of the entire archive, as reported by the hosted build")
    args = parser.parse_args()
    if bool(args.signed_zip) != bool(args.signed_sha256):
        parser.error("--signed-zip and --signed-sha256 must be used together")
    group = "higher" if args.higher else "physical"
    selector = "HigherPhysicalSlabs" if args.higher else "OccupationPhysicalSlabs"
    prefix = "HighPhysicalCutoff" if args.higher else "PhysicalLedgerCutoff"
    if args.higher and args.cutoff not in range(56,94):
        parser.error("The higher-size rectangle uses cutoffs 56 through 93")
    project = args.project.resolve()
    objects = project / ".lake/build/lib/lean"
    for required in (selector, "OriginalOccupationPhaseWindow", "GridLaterBudgets"):
        if not (objects / f"{required}.olean").is_file():
            parser.error(f"Missing verified input {required}. First run verify_ranges.py {group}.")
    reflection = runpy.run_path(str(HERE.parent / "lean/intermediate-sign-reflection/check.py"))
    closure = reflection["CLOSURE"]
    roots = reflection["NEW"] | {"AdaptiveLedgerPrefix", "PackedConvolutionSound", "PackedRecurrenceCheck"}
    ordered, frozen = reflection["proof_plan"](roots)
    closure["compile_closure"](project, ordered, frozen, new=roots, strict=True, reuse=True,
                               final="RepositoryQuotientAudit.original_ledger_gap_of_prefix_check")
    supplied = {"OriginalOccupationPhaseWindow", selector, "GridLaterBudgets",
                "RepositoryLedgerGapSigns"}
    support = "HighPhysicalRegion" if args.higher else "OriginalPhysicalLedger"
    lemma = "original_interlacing_of_high_physical_task" if args.higher else "original_interlacing_of_physical_task"
    new = {support, "OriginalPhysicalGapCriterion"}
    dirs = (HERE, HERE.parent / "lean/finite-halfaxis", *reflection["SOURCE_DIRS"])
    ordered, frozen = closure["plan"](support, new, dirs, supplied)
    closure["compile_closure"](project, ordered, frozen, new=new, strict=True, reuse=True,
                               final="RepositoryQuotientAudit."+lemma)
    high_widths = None
    if args.higher:
        work, tasks, high_widths = {}, [], {}
        for n,e,v,windows in high_windows.cutoff_rows(args.cutoff,list(high_windows.slabs())):
            tasks.append((n,e,v))
            work[n] = [[j,left,high_windows.BITS,right,high_windows.BITS] for j,left,right,_ in windows]
            high_widths.update({(n,j):width for j,_,_,width in windows})
        for module, decls in [("HighSizeLedgerSign",{"high_size_prefix_error","original_high_size_ledger_sign"}),
                              ("HighSizeLedgerGaps",{"original_high_ledger_gap_prefix"})]:
            reflection["AUDIT"](project,module,decls,HERE/f"{module}.lean")
    else:
        archive = selected_archive()
        if args.cutoff not in archive:
            parser.error("This cutoff has no surviving signed windows")
        slabs = json.loads((HERE / "occupancy-physical-results.json").read_bytes())["slabs"]
        tasks = [(n,e,v) for n,k,_,_,e,v,_ in entrances(slabs) if k==args.cutoff]
        work = archive[args.cutoff]
    audit = reflection["AUDIT"]
    with TemporaryDirectory() as temp:
        signed = Path(temp) / "signed"
        GEN["write"](signed, args.cutoff, high_windows.WIDTH if args.higher else WIDTH, 24, adaptive=True, gap_block=64, packed_recurrence=True,
                     selected_archive=work, module_prefix=prefix, width_choices=WIDTH_CHOICES, high_widths=high_widths)
        if args.signed_zip:
            restore_signs(project,signed,args.signed_zip,args.signed_sha256,reflection["COMPACT"]["COMMON"]["run"])
        else:
            for name, declarations in json.loads((signed / "plan.json").read_text()):
                audit(project, name, set(declarations), signed / f"{name}.lean")
        located = Path(temp) / "located"
        counts = write(located, args.cutoff, work, tasks, high=args.higher)
        for group in GEN["endpoint_groups"](work,64):
            n = group[0][0]
            name = f"{prefix}{args.cutoff}Located{n}"
            audit(project, name, {f"original_block{n}"}, located / f"{name}.lean")
        name = f"{prefix}{args.cutoff}RootLists"
        audit(project, name, {"original_selected_pair"}, located / f"{name}.lean")
        print("Checked original pairs, lower windows and sign groups:", *counts, flush=True)


if __name__ == "__main__":
    main()
