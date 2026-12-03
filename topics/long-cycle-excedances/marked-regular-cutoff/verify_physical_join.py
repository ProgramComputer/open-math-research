"""Rebuild one cutoff's surviving signed gaps and join them to the original root theorem."""

import argparse
from pathlib import Path
import json
import runpy
from tempfile import TemporaryDirectory

from check_physical_phases import entrances
from generate_physical_join import write
from generate_physical_windows import GEN, HERE, WIDTH, WIDTH_CHOICES, selected_archive


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cutoff", type=int)
    parser.add_argument("project", type=Path, help="the project checked by verify_ranges.py physical")
    args = parser.parse_args()
    project = args.project.resolve()
    objects = project / ".lake/build/lib/lean"
    for required in ("OccupationPhysicalSlabs", "OriginalOccupationPhaseWindow", "GridLaterBudgets"):
        if not (objects / f"{required}.olean").is_file():
            parser.error(f"Missing verified input {required}. First run verify_ranges.py physical.")
    reflection = runpy.run_path(str(HERE.parent / "lean/intermediate-sign-reflection/check.py"))
    closure = reflection["CLOSURE"]
    roots = reflection["NEW"] | {"AdaptiveLedgerPrefix", "PackedConvolutionSound", "PackedRecurrenceCheck"}
    ordered, frozen = reflection["proof_plan"](roots)
    closure["compile_closure"](project, ordered, frozen, new=roots, strict=True, reuse=True,
                               final="RepositoryQuotientAudit.original_ledger_gap_of_prefix_check")
    supplied = {"OriginalOccupationPhaseWindow", "OccupationPhysicalSlabs", "GridLaterBudgets",
                "RepositoryLedgerGapSigns"}
    new = {"OriginalPhysicalLedger"}
    ordered, frozen = closure["plan"]("OriginalPhysicalLedger", new, (HERE, HERE.parent / "lean/finite-halfaxis", *reflection["SOURCE_DIRS"]), supplied)
    closure["compile_closure"](project, ordered, frozen, new=new, strict=True, reuse=True,
                               final="RepositoryQuotientAudit.original_interlacing_of_physical_task")
    archive = selected_archive()
    if args.cutoff not in archive:
        parser.error("This cutoff has no surviving signed windows")
    slabs = json.loads((HERE / "occupancy-physical-results.json").read_bytes())["slabs"]
    tasks = [(n, e, v) for n, k, _, _, e, v, _ in entrances(slabs) if k == args.cutoff]
    work = archive[args.cutoff]
    audit = reflection["AUDIT"]
    with TemporaryDirectory() as temp:
        signed = Path(temp) / "signed"
        GEN["write"](signed, args.cutoff, WIDTH, 24, adaptive=True, gap_block=64, packed_recurrence=True,
                     selected_archive=work, module_prefix="PhysicalLedgerCutoff", width_choices=WIDTH_CHOICES)
        for name, declarations in json.loads((signed / "plan.json").read_text()):
            audit(project, name, set(declarations), signed / f"{name}.lean")
        located = Path(temp) / "located"
        counts = write(located, args.cutoff, work, tasks)
        for group in GEN["endpoint_groups"](work,64):
            n = group[0][0]
            name = f"PhysicalLedgerCutoff{args.cutoff}Located{n}"
            audit(project, name, {f"original_block{n}"}, located / f"{name}.lean")
        name = f"PhysicalLedgerCutoff{args.cutoff}RootLists"
        audit(project, name, {"original_selected_pair"}, located / f"{name}.lean")
        print("Checked original pairs, lower windows and sign groups:", *counts, flush=True)


if __name__ == "__main__":
    main()
