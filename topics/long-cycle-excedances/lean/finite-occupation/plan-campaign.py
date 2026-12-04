"""Plan disjoint cutoff lanes for both occupation cohorts at cutoff at least thirteen."""

import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def write_json(target, data):
    target.write_text(json.dumps(data, separators=(",", ":"))+"\n")


BASE_THEOREMS = ("original_finite_occupation_at_least_three_minus_one",
                 "original_finite_occupation_below_three")
TINY_THEOREMS = ("original_finite_occupation_low_cutoffs", "original_finite_occupation_double_boundary")


def build_roster(include_tiny=False):
    slabs, pairs = [], []
    directories = (HERE, HERE/"below-three", HERE/"tiny") if include_tiny else (HERE, HERE/"below-three")
    for directory in directories:
        fixture = json.loads((directory/"slabs.json").read_text())
        if fixture["scale"] != 10**10:
            raise ValueError(f"Unexpected fixed-point scale in {directory}")
        group = json.loads((directory/"phase-entrances.json").read_text())
        pairs.extend([k,n,e,v,len(slabs)+i] for k,n,e,v,i in group)
        slabs.extend(fixture["slabs"])
    expected = {(k,n) for n in range(1,251) for k in range(13,84)
                if 3*k-1<=n<=20*k or (2*k<n<=min(143,3*k-2))}
    if include_tiny:
        outside = {9: set(range(18,27))|{30,31,36,37},
                   10: {20,23,24,25,26,27,31,32,33,34}, 11: {26,27,34}, 12: set()}
        expected.update((k,n) for k in range(9,13) for n in range(2*k,251) if n not in outside[k])
        expected.update((k,2*k) for k in range(13,72))
    if len(expected) != len(pairs) or set((k,n) for k,n,*_ in pairs) != expected:
        raise ValueError("The combined original-pair roster differs from the disjoint target")
    return slabs,sorted(pairs)


def balance_lanes(costs, count):
    if not 1 <= count <= len(costs):
        raise ValueError(f"Lane count must lie in 1 through {len(costs)}")
    lanes = [[] for _ in range(count)]
    total = [0]*count
    for weight,key in sorted(costs,reverse=True):
        lane = min(range(count),key=total.__getitem__)
        lanes[lane].append(key)
        total[lane] += weight
    return [(sorted(lane),total[i]) for i,lane in enumerate(lanes)]


def cutoff_lanes(pairs, count):
    groups = defaultdict(list)
    for k,n,e,v,i in pairs:
        groups[k].append((n,e))
    costs = [(sum(4*(e-1) for n,e in group)+4*max(n for n,e in group), k)
             for k,group in groups.items()]
    return balance_lanes(costs,count)


def scalar_lanes(slabs, pairs, count):
    costs = []
    for i in sorted({i for _,_,_,_,i in pairs}):
        slab = slabs[i]
        last = int(5*(Fraction(slab["upper_aspect"])-1+Fraction(1,slab["min_cutoff"])))
        costs.append((last*(last+20)+2000,i))
    return balance_lanes(costs,count)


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
    if 9 in cutoffs:
        domains = []
        for k in range(9,13):
            sizes = [n for c,n,*_ in pairs if c==k]
            ranges = []
            for n in sizes:
                if ranges and n==ranges[-1][1]+1:
                    ranges[-1][1]=n
                else:
                    ranges.append([n,n])
            domains.append(f"  | {k} => "+" ∨ ".join(f"({a} ≤ n ∧ n ≤ {b})" for a,b in ranges))
        parts.extend(["def finiteOccupationLowSize (n k : ℕ) : Prop :=\n  match k with",
                      *domains,"  | _ => False"])
        parts.append("""theorem original_finite_occupation_low_cutoffs {n k : ℕ}
    (hk : 9 ≤ k) (hK : k ≤ 12) (h : finiteOccupationLowSize n k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  interval_cases k""")
        parts.extend(f"  · exact FiniteOccupationCutoff{k}.original_pairs h" for k in range(9,13))
        parts.append("\n#print axioms original_finite_occupation_low_cutoffs\n")
        parts.append("""theorem original_finite_occupation_double_boundary {k : ℕ}
    (hk : 13 ≤ k) (hK : k ≤ 71) :
    StrictNegativeInterlacing (enumerator (2*k) k).divX (enumerator (2*k+1) k).divX (2*k-2) ∧
    WeakRealInterlacing (enumerator (2*k) k) (enumerator (2*k+1) k) := by
  interval_cases k""")
        parts.extend(f"  · exact FiniteOccupationCutoff{k}.original_pairs (by omega)" for k in range(13,72))
        parts.append("\n#print axioms original_finite_occupation_double_boundary\n")
    parts.append("end RepositoryQuotientAudit\n")
    return "\n".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--lanes", type=int, default=8)
    parser.add_argument("--scalar-lanes", type=int, default=4)
    parser.add_argument("--include-tiny",action="store_true")
    args = parser.parse_args()
    slabs,pairs = build_roster(args.include_tiny)
    plan = cutoff_lanes(pairs,args.lanes)
    args.output.mkdir(parents=True,exist_ok=True)
    write_json(args.output/"phase-entrances.json",pairs)
    write_json(args.output/"slabs.json",{"scale":10**10,"slabs":slabs})
    write_json(args.output/"lanes.json",plan)
    write_json(args.output/"scalar-lanes.json",scalar_lanes(slabs,pairs,args.scalar_lanes))
    (args.output/"FiniteOccupationRange.lean").write_text(aggregate(pairs))
    print(len(pairs),"pairs",len(slabs),"slabs",sum(e-1 for _,_,e,_,_ in pairs),"early windows",flush=True)
    for name in ("FiniteOccupationRange.lean", "lanes.json", "phase-entrances.json",
                 "scalar-lanes.json", "slabs.json"):
        entry = args.output/name
        print(name,sha256(entry.read_bytes()).hexdigest(),flush=True)


if __name__ == "__main__":
    main()
