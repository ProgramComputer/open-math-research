"""Recheck the exact slab roster and independently reconstruct optional window rows."""

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
OCCUPATION = HERE.parents[1] / "marked-regular-cutoff"
SINE_SCALE = 10**7


def audit_plan(directory, scope):
    sys.path.insert(0, str(OCCUPATION))
    from occupancy_certificate import Slab, certify, SCALE

    raw = (directory / "slabs.json").read_bytes()
    fixture = json.loads(raw)
    if fixture["scale"] != SCALE:
        raise ValueError("Unexpected occupation scale")
    for row in fixture["slabs"]:
        slab = Slab(Fraction(row["lower_aspect"]), Fraction(row["upper_aspect"]),
                    row["min_cutoff"], row["max_cutoff"] or 0, row["min_k_sin"])
        if {"region": row["region"], **certify(slab)} != row:
            raise ValueError(f"Exact scalar replay differed at {slab}")

    phase = (directory / "phase-entrances.json").read_bytes()
    plan = json.loads(phase)
    roster = {}
    for k,n,e,v,i in plan:
        if (k,n) in roster or not (0 < e <= n//7 and 0 < i+1 <= len(fixture["slabs"])):
            raise ValueError((k,n,e,i))
        row = fixture["slabs"][i]
        if not row["min_cutoff"] <= k <= row["max_cutoff"]:
            raise ValueError((k,n,"cutoff"))
        if not Fraction(row["lower_aspect"])*k <= n <= Fraction(row["upper_aspect"])*k:
            raise ValueError((k,n,"aspect"))
        x = Fraction(3141592*e,1000000*n)
        sin_lower = x-x**3/6+x**5/120-x**7/5040
        if not (0 < Fraction(v,SINE_SCALE) <= sin_lower
                and Fraction(row["k_sin_floor"])*SINE_SCALE <= k*v
                and Fraction(row["load_floor"])*SINE_SCALE**2 <= n*v*v):
            raise ValueError((k,n,"sine"))
        roster[k,n] = e
    if scope == "tiny":
        short = {9: tuple(range(18,27))+(30,31,36,37),
                 10: (20,23,24,25,26,27,31,32,33,34), 11: (26,27,34), 12: ()}
        expected = {(k,n) for k in range(9,13) for n in range(2*k,251) if n not in short[k]}
        expected.update((k,2*k) for k in range(13,72))
    elif scope == "below-three":
        expected = {(k,n) for n in range(1,144) for k in range(13,72) if 2*k < n <= 3*k-2}
    else:
        expected = {(k,n) for n in range(1,251) for k in range(13,84) if 3*k-1 <= n <= 20*k}
    if set(roster) != expected or list(roster) != sorted(expected):
        raise ValueError("The ordered plan does not cover precisely the intended cohort")
    print(len(fixture["slabs"]),"rational slabs",sha256(raw).hexdigest(),flush=True)
    print(len(roster),"pairs",sum(e-1 for e in roster.values()),"early windows",
          sum(n//2-e for (_,n),e in roster.items()),"analytic windows",sha256(phase).hexdigest(),flush=True)
    return roster


def least_cycle_rows(k, last, width):
    from flint import fmpz_poly

    # A cycle of length m has Eulerian weights of order m-1. Using inclusion-
    # exclusion on descents makes the seed independent of the insertion table.
    cycle = {}
    for m in range(k,last+1):
        cycle[m] = fmpz_poly([
            sum((-1)**j*comb(m,j)*(i+1-j)**(m-1) for j in range(i+1))
            for i in range(min(width,m-1))
        ])
    rows = {}
    x = fmpz_poly([0,1])
    for n in range(k,last+1):
        row = fmpz_poly(cycle[n])
        for m in range(k,n-k+1):
            # Choose the other labels in the cycle containing the least label.
            row += (comb(n-1,m-1)*x*cycle[m]*rows[n-m]).truncate(width)
        rows[n] = row
    return rows


def audit_windows(roster, path, full):
    from flint import fmpq, fmpq_poly

    data = json.loads(path.read_text())
    widths = Counter()
    pairs = set()
    groups = {}
    for k,n,e,records in data:
        if (k,n) in pairs or roster.get((k,n)) != e or len(records) != e-1:
            raise ValueError((k,n,e,len(records)))
        pairs.add((k,n))
        groups.setdefault(k,[]).append((n,e,records))
    for k, selected in sorted(groups.items()):
        last = max(n for n,_,_ in selected)+1
        w = max(w for _,_,records in selected for *_,w,_ in records)
        use_full = full or any(not w for _,_,records in selected for *_,w,_ in records)
        rows = least_cycle_rows(k,last,last-1 if use_full else w)
        for n,e,records in selected:
            t = Fraction(e,n)
            max_height = 1/t-3*t
            M = (16*max_height*10**9/Fraction(693147180)).__ceil__()
            previous = fmpq(0)
            for expected,(i,a,ae,b,be,width,_) in enumerate(records):
                left,right = fmpq(a,1<<ae),fmpq(b,1<<be)
                if not (expected==i and previous<left<right and right**16*(1<<M)<1):
                    raise ValueError((k,n,i,"placement"))
                sign = (-1)**i
                for point, size, desired in [(left,n,sign),(right,n,-sign),
                                              (left,n+1,-sign),(right,n+1,-sign)]:
                    row = rows[size]
                    if use_full and not desired*fmpq_poly(row)(-point)>0:
                        raise ValueError((k,n,i,size,"full original sign"))
                    if width:
                        known = fmpq_poly(row.truncate(width))(-point)*desired
                        ratio = point*fmpq((width+2)**size,(width+1)**size)
                        tail = 2*(width+1)**size*point**width
                        if not ratio<=fmpq(1,2) or not known>tail:
                            raise ValueError((k,n,i,size,"prefix sign"))
                previous=right
                widths[width]+=1
    print(len(pairs),"pairs",sum(widths.values()),"windows",dict(sorted(widths.items())),
          sha256(path.read_bytes()).hexdigest(),flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("windows", type=Path, nargs="*")
    parser.add_argument("--full", action="store_true", help="also check complete rational polynomial signs")
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--below-three", action="store_true", help="check the separate lower-aspect roster")
    scope.add_argument("--tiny", action="store_true", help="check additions using the relaxed slab hypotheses")
    args = parser.parse_args()
    name = "tiny" if args.tiny else "below-three" if args.below_three else ""
    roster = audit_plan(HERE / name, name)
    for path in args.windows:
        audit_windows(roster,path,args.full)


if __name__ == "__main__":
    main()
