"""Join surviving signed gaps to the original root theorem at one cutoff or a batch."""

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
    parser.add_argument("--also-cutoffs", type=int, nargs="+", default=[],
                        help="verify additional lower-size cutoffs from the same signed archive")
    parser.add_argument("project", type=Path, help="the project checked by verify_ranges.py physical")
    band = parser.add_mutually_exclusive_group()
    band.add_argument("--higher",action="store_true",help="join the size-1000-to-1399 windows")
    band.add_argument("--upper",action="store_true",help="join the remaining pairs above size 3000")
    parser.add_argument("--used-rows",action="store_true",help="use just the numeric slabs for this cutoff")
    parser.add_argument("--signed-zip",type=Path,help="proof archive from a successful cutoff or lane")
    parser.add_argument("--signed-sha256",help="SHA-256 of the entire archive, as reported by the hosted build")
    args = parser.parse_args()
    if bool(args.signed_zip) != bool(args.signed_sha256):
        parser.error("--signed-zip and --signed-sha256 must be used together")
    high = args.upper or args.higher
    if args.also_cutoffs and high:
        parser.error("Additional cutoffs currently use the lower-size archive")
    if len(set([args.cutoff, *args.also_cutoffs])) != len(args.also_cutoffs) + 1:
        parser.error("Cutoffs must be distinct")
    individual = args.upper or args.used_rows
    group = "upper" if args.upper else "higher" if args.higher else "physical"
    selector = "HigherPhysicalSlabs" if args.higher else "OccupationPhysicalSlabs"
    prefix = "UpperPhysicalCutoff" if args.upper else "HighPhysicalCutoff" if args.higher else "PhysicalLedgerCutoff"
    if args.upper and args.cutoff not in range(167,223):
        parser.error("The upper band uses cutoffs 167 through 222")
    if args.higher and args.cutoff not in range(56,94):
        parser.error("The higher-size rectangle uses cutoffs 56 through 93")
    project = args.project.resolve()
    objects = project / ".lake/build/lib/lean"
    for required in ({"OriginalOccupationPhaseWindow","GridLaterBudgets"} | (set() if individual else {selector})):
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
    if individual:
        support = "CertifiedPhysicalRows"
        lemma = "original_interlacing_of_certified_rows"
    new = {support, "OriginalPhysicalGapCriterion"}
    dirs = (HERE, HERE.parent / "lean/finite-halfaxis", *reflection["SOURCE_DIRS"])
    ordered, frozen = closure["plan"](support, new, dirs, supplied)
    closure["compile_closure"](project, ordered, frozen, new=new, strict=True, reuse=True,
                               final="RepositoryQuotientAudit."+lemma)
    cutoffs = [args.cutoff, *args.also_cutoffs]
    archive, by_cutoff = {}, {}
    if not high:
        archive = selected_archive()
        slabs = json.loads((HERE / "occupancy-physical-results.json").read_bytes())["slabs"]
        for n, k, _, _, e, v, i in entrances(slabs):
            by_cutoff.setdefault(k, []).append((n, e, v, i))
    for cutoff in cutoffs:
        verify_cutoff(args, cutoff, project, reflection, high, individual, prefix, archive, by_cutoff)


def verify_cutoff(args, cutoff, project, reflection, high, individual, prefix, archive, by_cutoff):
    high_widths = None
    row_ids = None
    width = WIDTH
    if high:
        width = high_windows.UPPER_WIDTH if args.upper else high_windows.WIDTH
        rows = list(high_windows.upper_slabs() if args.upper else high_windows.slabs())
        cutoff_rows = high_windows.upper_cutoff_rows if args.upper else high_windows.cutoff_rows
        work, tasks, high_widths = {}, [], {}
        for n,e,v,windows in cutoff_rows(cutoff,rows):
            tasks.append((n,e,v))
            work[n] = [[j,left,high_windows.BITS,right,high_windows.BITS] for j,left,right,_ in windows]
            high_widths.update({(n,j):width for j,_,_,width in windows})
        if individual:
            row_ids = high_windows.used_slabs(rows,190 if args.upper else 187,cutoff,tasks)
        for module, decls in [("HighSizeLedgerSign",{"high_size_prefix_error","original_high_size_ledger_sign"}),
                              ("HighSizeLedgerGaps",{"original_high_ledger_gap_prefix"})]:
            reflection["AUDIT"](project,module,decls,HERE/f"{module}.lean")
    else:
        if cutoff not in archive:
            raise ValueError(f"No surviving signed windows at cutoff {cutoff}")
        chosen = by_cutoff[cutoff]
        tasks = [r[:3] for r in chosen]
        row_ids = [r[3] for r in chosen] if individual else None
        work = archive[cutoff]
    audit = reflection["AUDIT"]
    with TemporaryDirectory() as temp:
        signed = Path(temp) / "signed"
        signed_groups = list(GEN["endpoint_groups"](work,64))
        if signed_groups:
            GEN["write"](signed, cutoff, width, 24, adaptive=True, gap_block=64, packed_recurrence=True,
                         selected_archive=work, module_prefix=prefix, width_choices=WIDTH_CHOICES, high_widths=high_widths)
            if args.signed_zip:
                restore_signs(project,signed,args.signed_zip,args.signed_sha256,reflection["COMPACT"]["COMMON"]["run"])
            else:
                for name, declarations in json.loads((signed / "plan.json").read_text()):
                    audit(project, name, set(declarations), signed / f"{name}.lean")
        elif args.signed_zip:
            raise ValueError("All entrances are immediate at this cutoff")
        located = Path(temp) / "located"
        counts = write(located,cutoff,work,tasks,high=high,row_ids=row_ids,module_prefix=prefix)
        if individual:
            name = f"{prefix}{cutoff}Slabs"
            audit(project,name,set(),located/f"{name}.lean")
        starts = [chunk[0][0] for chunk in signed_groups] or [min(t[0] for t in tasks)]
        for n in starts:
            name = f"{prefix}{cutoff}Located{n}"
            audit(project, name, {f"original_block{n}"}, located / f"{name}.lean")
        name = f"{prefix}{cutoff}RootLists"
        audit(project, name, {"original_selected_pair","original_interlacing_in_ranges"}, located / f"{name}.lean")
        print("Checked original pairs, lower windows and sign groups:", *counts, flush=True)


if __name__ == "__main__":
    main()
