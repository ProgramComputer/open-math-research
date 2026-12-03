"""Plan disjoint cutoff lanes for both occupation cohorts at cutoff at least thirteen."""

import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def write_json(target, data):
    target.write_text(json.dumps(data, separators=(",", ":"))+"\n")


def build_roster():
    slabs, pairs = [], []
    for directory in (HERE, HERE/"below-three"):
        fixture = json.loads((directory/"slabs.json").read_text())
        if fixture["scale"] != 10**10:
            raise ValueError(f"Unexpected fixed-point scale in {directory}")
        group = json.loads((directory/"phase-entrances.json").read_text())
        pairs.extend([k,n,e,v,len(slabs)+i] for k,n,e,v,i in group)
        slabs.extend(fixture["slabs"])
    expected = {(k,n) for n in range(1,251) for k in range(13,84)
                if 3*k-1<=n<=20*k or (2*k<n<=min(143,3*k-2))}
    if len(expected) != len(pairs) or set((k,n) for k,n,*_ in pairs) != expected:
        raise ValueError("The combined original-pair roster differs from the disjoint target")
    return slabs,sorted(pairs)


def cutoff_lanes(pairs, count):
    groups = defaultdict(list)
    for k,n,e,v,i in pairs:
        groups[k].append((n,e,i))
    if not 1 <= count <= len(groups):
        raise ValueError(f"Lane count must lie in 1 through {len(groups)}")
    lanes = [[] for _ in range(count)]
    total = [0]*count
    costs = [(sum(4*(e-1) for _,e,_ in group) + 4*max(n for n,_,_ in group), k)
             for k,group in groups.items()]
    for weight,k in sorted(costs,reverse=True):
        lane = min(range(count),key=total.__getitem__)
        lanes[lane].append(k)
        total[lane] += weight
    return [(sorted(lane),total[i]) for i,lane in enumerate(lanes)]


def aggregate(pairs):
    cutoffs = sorted({k for k,*_ in pairs})
    imports = [f"import FiniteOccupationCutoff{k}" for k in cutoffs]
    parts = ["\n".join(imports), """import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxHeartbeats 0

namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite
"""]
    for name, upper, hypotheses in (
        ("original_finite_occupation_at_least_three_minus_one", 83,
         "(hstart : 3*k ≤ n+1) (hsize : n ≤ 250) (haspect : n ≤ 20*k)"),
        ("original_finite_occupation_below_three", 71,
         "(hstart : 2*k < n) (hsize : n ≤ 143) (haspect : n+1 < 3*k)"),
    ):
        parts.append(f"""theorem {name} {{n k : ℕ}} (hk : 13 ≤ k)
    {hypotheses} :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  have hK : k ≤ {upper} := by omega
  interval_cases k""")
        parts.extend(f"  · exact FiniteOccupationCutoff{k}.original_pairs (by omega)" for k in range(13,upper+1))
        parts.append(f"\n#print axioms {name}\n")
    parts.append("end RepositoryQuotientAudit\n")
    return "\n".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--lanes", type=int, default=8)
    args = parser.parse_args()
    slabs,pairs = build_roster()
    plan = cutoff_lanes(pairs,args.lanes)
    args.output.mkdir(parents=True,exist_ok=True)
    write_json(args.output/"phase-entrances.json",pairs)
    write_json(args.output/"slabs.json",{"scale":10**10,"slabs":slabs})
    write_json(args.output/"lanes.json",plan)
    (args.output/"FiniteOccupationRange.lean").write_text(aggregate(pairs))
    print(len(pairs),"pairs",len(slabs),"slabs",sum(e-1 for _,_,e,_,_ in pairs),"early windows",flush=True)
    for entry in sorted(args.output.iterdir()):
        print(entry.name,sha256(entry.read_bytes()).hexdigest(),flush=True)


if __name__ == "__main__":
    main()
