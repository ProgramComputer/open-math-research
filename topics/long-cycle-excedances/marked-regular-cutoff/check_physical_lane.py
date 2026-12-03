"""Check one disjoint batch of lower-size cutoffs in a shared pinned Lean project."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
import shutil

from generate_physical_windows import GEN, HERE, WIDTH, WIDTH_CHOICES, selected_archive


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lane",type=int,choices=range(10))
    parser.add_argument("project",type=Path,help="fresh pinned project")
    parser.add_argument("receipts",type=Path,help="store every completed cutoff's checked proof")
    parser.add_argument("--imports",type=Path)
    args = parser.parse_args()
    project = args.project.resolve()
    audit = runpy.run_path(str(HERE.parent / "lean/intermediate-sign-reflection/check.py"))
    selected = selected_archive()
    if set(selected) != set(range(20,100)):
        raise ValueError("Unexpected physical cutoff range")
    # The two pilots already have separate, retained builds.
    cutoffs = [k for k in sorted(selected) if (k-20)%10==args.lane and k not in (20,50)]
    args.receipts.mkdir(parents=True,exist_ok=True)
    audit["prepare"](project,args.imports.resolve() if args.imports else None,True,True)
    for k in cutoffs:
        generated = project/f"generated-ledger-{k}"
        GEN["write"](generated,k,WIDTH,24,adaptive=True,gap_block=64,packed_recurrence=True,
                     selected_archive=selected[k],module_prefix="PhysicalLedgerCutoff",width_choices=WIDTH_CHOICES)
        audit["audit_generated"](project,generated)
        receipt = args.receipts/str(k)
        shutil.copytree(generated,receipt)
        objects = {}
        for module,_ in json.loads((generated/"plan.json").read_text()):
            obj = project/".lake/build/lib/lean"/f"{module}.olean"
            path = receipt/obj.name
            shutil.copyfile(obj,path)
            objects[path.name] = sha256(path.read_bytes()).hexdigest()
        (receipt/"object-hashes.txt").write_text("".join(f"{v}  {n}\n" for n,v in sorted(objects.items())))
        print(f"Completed cutoff {k} with {sum(map(len,selected[k].values()))} signed windows",flush=True)


if __name__ == "__main__":
    main()
