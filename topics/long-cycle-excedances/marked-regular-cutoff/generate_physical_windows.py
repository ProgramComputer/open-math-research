"""Generate original-row sign proofs for the residual ranks after testing both slab floors."""

import argparse
from collections import Counter, defaultdict
import gzip
from hashlib import sha256
import json
from pathlib import Path
import runpy

from check_phase_entrances import ledger_file
from check_physical_phases import entrances


HERE = Path(__file__).resolve().parent
GEN = runpy.run_path(str(HERE.parent / "lean/intermediate-sign-reflection/generate.py"))
WIDTH = 16
WIDTH_CHOICES = range(8, WIDTH)
PHYSICAL_SHA = "18b0876a3df498d28fd81e9f98024e48ee32abc63c7b7a6193948c17abc6b0eb"


def selected_archive():
    raw = (HERE / "occupancy-physical-results.json").read_bytes()
    if sha256(raw).hexdigest() != PHYSICAL_SHA:
        raise ValueError("Unexpected physical slab table")
    limits = {(n,k): (first, e) for n,k,first,_,e,_,_ in entrances(json.loads(raw)["slabs"]) if first < e}
    manifest = json.loads(ledger_file("manifest.json"))
    stream = sha256()
    selected = defaultdict(lambda: defaultdict(list))
    for shard in manifest["shards"]:
        compressed = ledger_file(shard["file"])
        if sha256(compressed).hexdigest() != shard["gzip_sha256"]:
            raise ValueError(shard["file"])
        data = gzip.decompress(compressed)
        stream.update(data)
        for line in data.splitlines():
            n,k,j,*bounds = map(int,line.split(b","))
            interval = limits.get((n,k))
            if interval is not None and interval[0] <= j < interval[1]:
                selected[k][n].append([j,*bounds])
    if stream.hexdigest() != GEN["STREAM_SHA"]:
        raise ValueError("Unexpected original ledger")
    for (n,k),(first,e) in limits.items():
        if [g[0] for g in selected[k][n]] != list(range(first,e)):
            raise ValueError(f"Incomplete or unordered ranks for {(n,k)}")
    return selected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--estimate", action="store_true", help="check widths for all 80 cutoffs")
    group.add_argument("--cutoff", type=int, help="generate one complete cutoff's selected signs")
    parser.add_argument("--output", type=Path, help="new module directory")
    parser.add_argument("--project", type=Path, help="fresh pinned project for compiling and replaying the cutoff")
    parser.add_argument("--imports", type=Path, help="authenticated common-pin archive for --project")
    args = parser.parse_args()
    if args.cutoff is not None and (args.output is None) == (args.project is None):
        parser.error("Specify one of --output or --project for a cutoff")
    if args.imports and not args.project:
        parser.error("--imports requires --project")
    selected = selected_archive()
    if args.cutoff is not None:
        if args.cutoff not in selected:
            parser.error("This cutoff has no residual sign obligations")
        def generate(output):
            GEN["write"](output, args.cutoff, WIDTH, 24, adaptive=True, gap_block=64, packed_recurrence=True,
                         selected_archive=selected[args.cutoff], module_prefix="PhysicalLedgerCutoff",
                         width_choices=WIDTH_CHOICES)
        if args.project:
            audit = runpy.run_path(str(HERE.parent / "lean/intermediate-sign-reflection/check.py"))
            audit["check"](args.project.resolve(), args.imports.resolve() if args.imports else None,
                           args.cutoff, WIDTH, 24, True, 64, True, generate_modules=generate)
        else:
            generate(args.output)
        return
    totals = Counter()
    widths = Counter()
    for k, work in sorted(selected.items()):
        last = max(work)+1
        weights, rows = GEN["rounded_rows"](k, WIDTH, last)
        schedule = GEN["prefix_schedule"](work, rows, WIDTH, WIDTH_CHOICES)
        width = max(schedule.values())
        widths.update(schedule.values())
        totals.update(pairs=len(work), ranks=len(schedule), recurrence_steps=last-k,
                      sign_modules=sum(1 for _ in GEN["endpoint_groups"](work,64)),
                      recurrence_products=(last-k)*sum(min(i,len(weights)) for i in range(1,width)))
        print(f"cutoff {k}, {len(schedule)} signed windows, maximum width {width}", flush=True)
    print(json.dumps({"cutoffs":len(selected),"widths":dict(sorted(widths.items())),**totals},indent=2))


if __name__ == "__main__":
    main()
