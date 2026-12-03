"""Regenerate the ledger inputs and recheck their generalized slab dependencies."""
import argparse
from functools import partial
import json
from pathlib import Path
import re
import runpy
import subprocess

from align_occupation import GENERALIZED, rebuild
from assemble import ROOTS, TOPIC
from check_cover import audit
from pack_modules import imports, pack
from physical_groups import CONFIG, partitions, roots
from restore_modules import fetch, restore_bundle
from restore_physical import restore


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=int, choices=range(4))
    parser.add_argument("physical_topic", type=Path)
    parser.add_argument("project", type=Path)
    args = parser.parse_args()
    config = json.loads(CONFIG.read_text())
    records = partitions(config)[args.index]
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
    record = config["aligned"]
    download = partial(fetch, project.parent)
    restore_bundle(project, download(record), record["member"], ROOTS["physical"])
    restore(project, args.physical_topic.resolve(), records, download, complete=False)
    # Compute the full dependency closure, including indirect paths through
    # the common library. Only that library has already been realigned.
    from graphlib import TopologicalSorter
    sources = {p.stem: p for p in project.glob("*.lean")}
    graph = {m: set(imports(p.read_bytes())) & sources.keys() for m, p in sources.items()}
    changed = set(GENERALIZED)
    for m in TopologicalSorter(graph).static_order():
        if graph[m] & changed:
            changed.add(m)
    selected = {m for m in changed if m.startswith("PhysicalLedgerCutoff")}
    required = {m for m in graph if re.fullmatch(r"PhysicalLedgerCutoff\d+(?:Slabs|Located\d+|RootLists)", m)}
    if not roots(records) <= required <= selected:
        raise ValueError("The generalized definition did not reach every expected root")
    affected = rebuild(project, selected, 2)
    for name in sorted(roots(records)):
        if name not in affected:
            raise ValueError(f"Missing recompiled module {name}")
        stem = name.removesuffix("RootLists")
        decls = [stem + "." + t for t in ("original_selected_pair", "original_interlacing_in_ranges")]
        text = "import " + name + "\n" + "".join("#print axioms RepositoryQuotientAudit." + d + "\n" for d in decls)
        result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=project,
                                input=text, text=True, stdout=subprocess.PIPE, check=True)
        print(result.stdout, flush=True)
        audit(result.stdout, decls)
        run(project, "lake", "env", "leanchecker", "--verbose", name)
        print("kernel_replay_exit=0", name, flush=True)
    pack(project, roots(records), [], project.parent / f"physical-{args.index}.tar.gz")


if __name__ == "__main__":
    main()
