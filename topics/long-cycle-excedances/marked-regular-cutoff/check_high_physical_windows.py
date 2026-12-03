"""Construct rigorous dyadic windows in the lower and upper higher-size bands."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import runpy
from math import comb, isqrt

from check_phase_entrances import first_rank
from check_physical_phases import accepts, sine_numerator
from generate_physical_join import group_fences, write as write_join
from generate_physical_windows import GEN
from occupancy_certificate import SCALE, Slab, certify

BITS = 384
DEN = 1 << BITS
WIDTH = 24
UPPER_WIDTH = 32


def slabs():
    # All three proofs use n sin² θ ≥ 2. The rational angular floors differ.
    for aspect, angle in [(15, "3"), (16, "25/8"), (17, "25/8")]:
        s = Slab(Fraction(aspect), Fraction(aspect+1), (1000+aspect)//(aspect+1), 32*aspect, 8)
        yield certify(s, Fraction(angle))


def upper_slabs():
    for x,minimum,denominator,angle in [(16,176,854,"61/16"),(17,167,907,"31/8"),(17,167,726,"55/16")]:
        yield certify(Slab(Fraction(x),Fraction(x+1),minimum,denominator,8),Fraction(angle))


def used_slabs(rows, start, k, tasks):
    ids = set()
    for n,e,_ in tasks:
        ids.add(next(i for i,r in enumerate(rows,start) if r["min_cutoff"] <= k
                     and Fraction(r["lower_aspect"])*k <= n <= Fraction(r["upper_aspect"])*k
                     and accepts(Fraction(r["load_floor"]),Fraction(r["k_sin_floor"]),n,k,e)))
    return ids


def upper_entrances(k, rows):
    for n in range(max(3001,16*k),18*k):
        if (k >= 203 and n <= 17*k) or (k >= 184 and n == 16*k):
            continue
        first = first_rank(n)
        active = [r for r in rows if r["min_cutoff"] <= k and
                  Fraction(r["lower_aspect"])*k <= n <= Fraction(r["upper_aspect"])*k]
        for e in range(first,first+4):
            if any(accepts(Fraction(r["load_floor"]),Fraction(r["k_sin_floor"]),n,k,e) for r in active):
                yield n,first,e
                break
        else:
            raise ValueError(f"No certified upper entrance for {(n,k)}")


@cache
def phase_bounds(n, j):
    """Outward dyadics for exp(-π cot(πj/n)), using degree-sixteen log fences."""
    t = Fraction(j, n)
    if not 0 < 7*t <= 1:
        raise ValueError(f"Log fence unavailable at {(n,j)}")
    low = int(16*(1/t-Fraction(7,2)*t)*10**9/693147181)
    scaled = 16*(1/t-3*t)*10**9/693147180
    high = -(-scaled.numerator//scaled.denominator)

    def sixteenth_root(exponent):
        value = 1 << max(0,16*BITS-exponent)
        for _ in range(4):
            value = isqrt(value)
        return value

    left, right = sixteenth_root(high), sixteenth_root(low)+1
    if left**16 << high >= 1 << (16*BITS):
        left -= 1
    if not 0 <= left**16 << high < 1 << (16*BITS) < right**16 << low:
        raise ValueError("Failed strict dyadic enclosure")
    ls, rs = max(0,left.bit_length()-8), max(0,right.bit_length()-8)
    return max(0,((left>>ls)-1)<<ls), ((right>>rs)+2)<<rs


def exact_rows(k, last, width=WIDTH):
    weights = GEN["SOURCE"]["ordinary_eulerian"](k-1)[:width]
    tab = [[0]*width for _ in range(k)]+[weights+[0]*(width-len(weights))]
    for n in range(k,last):
        previous, lag = tab[n], tab[n+1-k]
        choose = comb(n,k-1)
        row = [previous[0]]
        for i in range(1,width):
            convolution = sum(w*lag[i-1-j] for j,w in enumerate(weights[:i]))
            row.append((i+1)*previous[i]+(n-i)*previous[i-1]+choose*convolution)
        tab.append(row)
    return tab


@cache
def tail_powers(n, width):
    return (width+1)**n, (width+2)**n


def sign_ok(n, row, p, sign, width, multiplier, *, coarse=False):
    if not 0 < 2*p <= DEN:
        raise ValueError("Point outside Horner range")
    alternating = positive = 0
    for c in reversed(row[:width]):
        alternating = c-((p*alternating)>>BITS)
        positive = c-((-p*positive)>>BITS)
    margin = sign*alternating-2-multiplier*((positive+2**36-1)>>36)
    if margin <= 0:
        return False
    u,v = tail_powers(n,width)
    if coarse:
        # If the geometric ratio is at most one half, twice the first
        # omitted term bounds the tail.  The dyadic comparison rounds up.
        shift = BITS-p.bit_length()
        if 2*v <= u << shift and (2*u >> (shift*width)) < margin:
            return True
    difference = DEN*u-p*v
    return difference > 0 and DEN*u*u*p**width < (margin*difference)<<(BITS*width)


def window(n, j, exact, rounded, *, max_width=WIDTH, fast=False):
    left, right = phase_bounds(n,j)[1], phase_bounds(n,j+1)[0]
    sign = 1 if j%2 else -1
    def old(p, s):
        return sign_ok(n,exact[n],p,s,max_width,0,coarse=fast)
    if not (left < right and old(left,sign) and old(right,-sign)):
        raise ValueError(f"Missing original phase sign at {(n,j)}")
    for _ in range(80):
        probes = [(n,left,sign),(n,right,-sign),(n+1,left,-sign),(n+1,right,-sign)]
        if not fast or all(sign_ok(n+1,rounded[n+1],p,-sign,max_width,16,coarse=True) for p in (left,right)):
            for width in range(max(6,j-2),max_width+1):
                if fast and not all(sign_ok(m,rounded[m],p,s,width,16,coarse=True) for m,p,s in probes):
                    continue
                if (all(sign_ok(m,rounded[m],p,s,width,16) for m,p,s in probes)
                        and all(sign_ok(m,exact[m],p,s,width,0) for m,p,s in probes)):
                    return left,right,width
        for middle in ((left+right)//2,(3*left+5*right)//8,(5*left+3*right)//8):
            if old(middle,sign):
                left = middle
                break
            if old(middle,-sign):
                right = middle
                break
        else:
            raise ValueError(f"Could not sharpen original root bracket at {(n,j)}")
    raise ValueError(f"No common prefix certificate at {(n,j)}")


def upper_cutoff_rows(k, rows):
    plan = list(upper_entrances(k,rows))
    needed = [n for n,first,e in plan if first < e]
    if needed:
        last = max(needed)+1
        exact = exact_rows(k,last,UPPER_WIDTH)
        _,words = GEN["rounded_rows"](k,UPPER_WIDTH,last)
        rounded = {m:list(map(GEN["SOURCE"]["decode"],words[m])) for n in needed for m in (n,n+1)}
        del words
    for n,first,e in plan:
        windows = [(j,*window(n,j,exact,rounded,max_width=UPPER_WIDTH,fast=True)) for j in range(first,e)]
        group_fences([(n,j,left,BITS,right,BITS) for j,left,right,_ in windows])
        yield n,e,sine_numerator(n,e),windows


def cutoff_rows(k, rows):
    start, stop = max(1000,15*k),min(1400,18*k)
    exact = exact_rows(k,stop)
    _, words = GEN["rounded_rows"](k,WIDTH,stop)
    rounded = [list(map(GEN["SOURCE"]["decode"], row)) for row in words]
    for n in range(start,stop):
        slab = rows[n//k-15]
        if not (slab["min_cutoff"] <= k and Fraction(slab["lower_aspect"]) <= Fraction(n,k) <= Fraction(slab["upper_aspect"])):
            raise ValueError(f"Wrong slab at {(n,k)}")
        first = first_rank(n)
        for e in range(first,n//7):
            if accepts(Fraction(slab["load_floor"]),Fraction(slab["k_sin_floor"]),n,k,e):
                break
        else:
            raise ValueError(f"Missing entrance at {(n,k)}")
        windows = [(j,*window(n,j,exact,rounded)) for j in range(first,e)]
        group_fences([(n,j,left,BITS,right,BITS) for j,left,right,_ in windows])
        yield n,e,sine_numerator(n,e),windows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upper",action="store_true",help="remaining pairs above lower size 3000")
    parser.add_argument("--cutoff",type=int)
    parser.add_argument("--slabs",action="store_true")
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--join-output",type=Path,help="generate the angular placement and root-list modules")
    output.add_argument("--project",type=Path,help="compile and replay the signs in a fresh pinned project")
    parser.add_argument("--imports",type=Path,help="authenticated common-pin objects for --project")
    output.add_argument("--lean-output",type=Path,help="generate and hash one cutoff's Lean sign modules")
    args = parser.parse_args()
    build = args.lean_output or args.join_output or args.project
    if build and (args.cutoff is None or args.slabs):
        parser.error("Generating Lean modules requires a single cutoff")
    if args.imports and not args.project:
        parser.error("--imports requires --project")
    cutoffs = range(167,223) if args.upper else range(56,94)
    if args.cutoff is not None and args.cutoff not in cutoffs:
        parser.error(f"The selected band uses cutoffs {cutoffs.start} through {cutoffs.stop-1}")
    rows = list(upper_slabs() if args.upper else slabs())
    table_width = UPPER_WIDTH if args.upper else WIDTH
    prefix = "UpperPhysicalCutoff" if args.upper else "HighPhysicalCutoff"
    if args.slabs:
        print(json.dumps({"scale":SCALE,"slabs":[{"region":"physical_angle",**r} for r in rows]},indent=2))
        return
    archive, widths, tasks = {}, {}, []
    digest = sha256()
    totals, histogram = Counter(),Counter()
    for k in ([args.cutoff] if args.cutoff else cutoffs):
        for n,e,v,windows in (upper_cutoff_rows if args.upper else cutoff_rows)(k,rows):
            digest.update(f"{n},{k},{e},{v}\n".encode())
            totals.update(pairs=1,windows=len(windows))
            if build:
                tasks.append((n,e,v))
                archive[n] = [[j,left,BITS,right,BITS] for j,left,right,_ in windows]
                widths.update({(n,j):width for j,_,_,width in windows})
            for j,left,right,width in windows:
                digest.update(f"{j},{left},{right},{width}\n".encode())
                histogram[width] += 1
        tail_powers.cache_clear()
        print(k,totals["pairs"],totals["windows"],flush=True)
    if build:
        def generate(directory):
            GEN["write"](directory,args.cutoff,table_width,24,adaptive=True,gap_block=64,packed_recurrence=True,
                         selected_archive=archive,module_prefix=prefix,high_widths=widths)
        if not widths and not args.join_output:
            parser.error("This cutoff needs only the geometric entrance; use --join-output")
        if args.project:
            topic = Path(__file__).resolve().parent
            audit = runpy.run_path(str(topic.parent/"lean/intermediate-sign-reflection/check.py"))
            modules = [(topic/"HighSizeLedgerSign.lean",{"high_size_prefix_error","original_high_size_ledger_sign"}),
                       (topic/"HighSizeLedgerGaps.lean",{"original_high_ledger_gap_prefix"})]
            audit["check"](args.project.resolve(),args.imports.resolve() if args.imports else None,
                           args.cutoff,table_width,24,True,64,True,generate_modules=generate,additional_modules=modules)
        elif args.join_output:
            write_join(args.join_output,args.cutoff,archive,tasks,high=True,
                       row_ids=used_slabs(rows,190,args.cutoff,tasks) if args.upper else None,module_prefix=prefix)
        else:
            generate(args.lean_output)
    print(json.dumps(dict(**totals,widths=sorted(histogram.items()),sha256=digest.hexdigest()),indent=2))


if __name__ == "__main__":
    main()
