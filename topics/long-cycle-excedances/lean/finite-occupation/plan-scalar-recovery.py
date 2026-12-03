"""Redistribute scalar slabs after an interrupted hosted campaign."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import re
import runpy


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--max-lanes", type=int, default=12)
    parser.add_argument("--held-lane", action="append", type=int, default=[])
    args = parser.parse_args()
    if args.max_lanes < 1:
        parser.error("At least one lane is required")
    planner = runpy.run_path(str(Path(__file__).with_name("plan-campaign.py")))
    slabs, pairs = planner["build_roster"](True)
    expected = {index for *_, index in pairs}
    old_lanes = planner["scalar_lanes"](slabs,pairs,12)
    if any(not 0<=lane<len(old_lanes) for lane in args.held_lane):
        parser.error("Unexpected original scalar lane")
    held = {index for lane in args.held_lane for index in old_lanes[lane][0]}
    retained = set()
    for checkpoint in args.checkpoint.glob("scalar-*/*"):
        match = re.fullmatch(r"OccupationSlab([0-9]+)", checkpoint.name)
        if not checkpoint.is_dir() or not match:
            raise ValueError(f"Unexpected scalar checkpoint {checkpoint}")
        index = int(match[1])-900
        if index not in expected or index in retained:
            raise ValueError(f"Unknown or repeated scalar checkpoint {checkpoint}")
        retained.add(index)

    def estimated_seconds(index):
        slab = slabs[index]
        bins = int(5*(Fraction(slab["upper_aspect"])-1+Fraction(1,slab["min_cutoff"])))
        return 90 + 5*bins + bins*bins//10

    missing = expected-retained-held
    weighted = [(estimated_seconds(index),index) for index in missing]
    lanes = planner["balance_lanes"](weighted,min(args.max_lanes,len(missing))) if missing else []
    matrix = {"include": [{"first": min(indices),
                           "indices": " ".join(map(str,sorted(indices,key=estimated_seconds,reverse=True)))}
                          for indices,_ in lanes]}
    print("repair="+str(bool(missing)).lower())
    print("reuse="+str(bool(retained)).lower())
    print("matrix="+json.dumps(matrix,separators=(",", ":")))
    print(f"retained={len(retained)}")
    print(f"held={len(held-retained)}")
    print(f"missing={len(missing)}")


if __name__ == "__main__":
    main()
