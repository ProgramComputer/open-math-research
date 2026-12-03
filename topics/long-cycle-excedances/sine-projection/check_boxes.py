"""Exact continuous-box search for the three unshifted determinant bands."""

import argparse
from collections import Counter
from dataclasses import asdict, dataclass
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
import importlib.util
import json
from math import ceil, floor, isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "lower-aspect-13"))
import check_minor as minor
import generate_amplitude as amplitude

BANDS = {10: (1143, 91, 104), 11: (1415, 84, 118), 12: (1728, 77, 133)}
GRID = 65536


@dataclass(frozen=True)
class Region:
    first: int
    last: int
    k_lo: int
    k_hi: int
    s2_lo: int
    s2_hi: int


def round_up(x):
    return Q(ceil(GRID*x), GRID)


def checked_slabs(rows, aspect, independent=None):
    records = []
    for name,row in rows.items():
        if Q(row["lower_aspect"]) != aspect:
            continue
        first, last = row["min_cutoff"], row["max_cutoff"]
        angle = Q(row["k_sin_floor"])
        if independent is not None:
            slab = independent.Slab(Q(aspect), Q(aspect+1), first, last, row["min_k_sin"])
            actual = independent.certify(slab, angle)
            if any(actual.get(key) != value for key,value in row.items() if key != "region"):
                raise ValueError(f"Independent occupation computation differs for {name}")
        if row["margin_floor_millionths"] <= 0:
            raise ValueError(f"Nonpositive occupation margin at {name}")
        records.append((name, first, last, Q(row["load_floor"]), angle))
    return records


def angular_phase_cap(region):
    lo = Q(region.s2_lo, 2)
    root = Q(isqrt(16*(region.k_lo-1)), 4)
    density = 1/lo + Q(2,5)/root
    power = (1+(minor.PI_HI/lo)**2)**(region.k_hi//2)
    return round_up(minor.PI_HI/lo + minor.PI_HI*density*power)


@cache
def boundary_cap(margin):
    return Q(1+floor(GRID/(1+minor.exponential_tail(margin, 16))), GRID)


def try_fourier(region, aspect):
    a,b,lo,hi = region.k_lo,region.k_hi,region.s2_lo,region.s2_hi
    if lo < 10:
        return None
    size_floor = region.first
    box = (a,b,lo,hi)
    amp = amplitude.ContourRange(size_floor, aspect, Q(183,20), box, "", "", True)
    log_upper = amplitude.scalar_box(box,amp).log_bound
    # A strict upper bound leaves room for the open Lean contour inequality.
    margin = Q(ceil(-GRID*log_upper)-1, GRID)
    if margin <= 0:
        return None
    residue_box = (a,b,lo//2,(hi+1)//2)
    residue = minor.ResidueRange(size_floor, aspect, 4, residue_box, "")
    poles = minor.pole_bounds(residue_box,residue)
    existing = minor.joint_caps(poles)
    if existing is None or existing[0] > Q(1,2) or existing[1] >= 1:
        return None
    z = angular_phase_cap(region)
    lower_cosine = 1-z*z/2
    if lower_cosine <= 0:
        return None
    cap = boundary_cap(margin)
    old, successor = cap, 2*cap
    for label, exponent in poles:
        ratio = 1/(1+minor.exponential_tail(-exponent,16))
        old += ratio
        successor += label*ratio
    slack = lower_cosine**2-old**2-successor**2
    if slack <= 0:
        return None
    return {"case":"fourier","margin":str(margin),"cap":str(cap),"phase":str(z),
            "slack_millionths":floor(slack*10**6)}


def build(region, aspect, slabs):
    a,b,lo,hi = region.k_lo,region.k_hi,region.s2_lo,region.s2_hi
    first = max(region.first,aspect*a)
    last = min(region.last,(aspect+1)*b-1)
    def leaf(data):
        return {"bounds":asdict(region),**data}
    if first>last:
        return leaf({"case":"empty_size"})
    if Q(lo*lo,4) > (last-1)*minor.PI_HI**2:
        return leaf({"case":"empty_phase"})
    start_rank = isqrt(49*first//400)+1
    if lo*start_rank>2*last:
        return leaf({"case":"before_middle","rank_floor":start_rank})
    sigma = minor.PI_LO**2/(Q(hi*hi,4)+minor.PI_LO**2)
    for name,minimum,maximum,load,angle in slabs:
        if minimum<=a and b<=maximum and first*sigma>=load and a*a*sigma>=angle*angle:
            return leaf({"case":"occupation","slab":name})
    actual = Region(first,last,a,b,lo,hi)
    proof = try_fourier(actual,aspect)
    if proof:
        return leaf(proof)
    if a<b and (b-a>=2*(hi-lo) or hi-lo<=1):
        m=(a+b)//2
        children=[Region(first,last,a,m,lo,hi),Region(first,last,m+1,b,lo,hi)]
        key="cutoff"
    elif hi-lo>1:
        m=(hi+lo)//2
        children=[Region(first,last,a,b,lo,m),Region(first,last,a,b,m,hi)]
        key="height"
    elif first<last:
        m=(first+last)//2
        children=[Region(first,m,a,b,lo,hi),Region(m+1,last,a,b,lo,hi)]
        key="size"
    else:
        return leaf({"case":"open"})
    return {"split":key,"at":m,"children":[build(r,aspect,slabs) for r in children]}


def leaves(tree):
    if "case" in tree:
        yield tree
    else:
        for child in tree["children"]:
            yield from leaves(child)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--occupation",type=Path,help="also regenerate the four input records with the independent occupation program from PR 413")
    parser.add_argument("--output",type=Path,help="write full exact partition and rational caps")
    parser.add_argument("--aspects",type=int,choices=tuple(BANDS),nargs="+",default=list(BANDS))
    args=parser.parse_args()
    module=None
    if args.occupation:
        spec=importlib.util.spec_from_file_location("occupation_certificate",args.occupation)
        module=importlib.util.module_from_spec(spec)
        sys.modules[spec.name]=module
        spec.loader.exec_module(module)
    rows_by_name=json.loads((HERE/"occupation-slabs.json").read_text())
    if args.output:
        args.output.mkdir(parents=True,exist_ok=True)
    pending=0
    for aspect in args.aspects:
        maximum,a,b=BANDS[aspect]
        height=1+isqrt(484*(maximum-1)//49)
        slabs=checked_slabs(rows_by_name,aspect,module)
        tree=build(Region(1000,maximum,a,b,0,2*height),aspect,slabs)
        rows=list(leaves(tree))
        counts=Counter(row["case"] for row in rows)
        pending+=counts["open"]
        pairs=sum(aspect*k<=n<(aspect+1)*k for n in range(1000,maximum+1) for k in range(a,b+1))
        data=json.dumps(tree,separators=(",",":"),sort_keys=True).encode()
        print(aspect,pairs,dict(counts),"minimum Fourier slack in millionths",
              min(row["slack_millionths"] for row in rows if row["case"]=="fourier"),
              "SHA-256",sha256(data).hexdigest(),flush=True)
        if args.output:
            (args.output/f"aspect-{aspect}.json").write_bytes(data)
    if pending:
        raise SystemExit(f"{pending} unresolved scalar cells")


if __name__=="__main__":
    main()
