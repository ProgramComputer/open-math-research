"""Generate kernel-checkable certificates for the Fourier leaves of a projection band."""
import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path

from check_boxes import BANDS, HERE, Region, amplitude, build, checked_slabs, leaves
from math import isqrt

NS = "RepositoryQuotientAudit"
ARITH = "OpenMathResearch.LongCycleExcedances.RationalAmplitude"
BATCH_SIZE = 8


@dataclass(frozen=True)
class FourierLeaf:
    index: int
    region: Region
    contour: amplitude.Leaf
    margin: str
    cap: str
    phase: str


def leaf_data(aspect):
    upper, first_k, last_k = BANDS[aspect]
    height = 1+isqrt(484*(upper-1)//49)
    root = Region(1000, upper, first_k, last_k, 0, 2*height)
    slabs = checked_slabs(json.loads((HERE/"occupation-slabs.json").read_text()), aspect)
    tree = build(root, aspect, slabs)
    prefix = f"Projection{aspect}Fourier"
    slab = amplitude.ContourRange(root.first, aspect, Fraction(183,20),
                                  (first_k,last_k,0,2*height),prefix,prefix,True)
    result = []
    for index, row in enumerate(leaves(tree)):
        if row["case"] != "fourier":
            continue
        b = Region(**row["bounds"])
        actual = Region(max(b.first,aspect*b.k_lo), min(b.last,(aspect+1)*b.k_hi-1),
                        b.k_lo, b.k_hi, b.s2_lo, b.s2_hi)
        if actual.first > actual.last:
            raise ValueError("Fourier proof assigned to empty size interval")
        box = (b.k_lo, b.k_hi, b.s2_lo, b.s2_hi)
        local = amplitude.ContourRange(actual.first,aspect,slab.harmonic_loss,box,prefix,prefix,True)
        contour = amplitude.scalar_box(box,local)
        if contour.log_bound >= -Fraction(row["margin"]):
            raise ValueError("The dyadic contour margin does not cover this tightened box")
        result.append(FourierLeaf(index,actual,contour,row["margin"],row["cap"],row["phase"]))
    return prefix, slab, result


def emit_batch(output, aspect, prefix, part, group, traces):
    namespace = f"{NS}.{prefix}"
    common = ["set_option autoImplicit false", "set_option maxHeartbeats 0", "set_option maxRecDepth 60000"]
    arithmetic_name = f"{prefix}Arithmetic{part:03d}"
    arithmetic = ["import ProjectionNumericCap", "", *common, "open OpenMathResearch.IntermediateMinorPoles",
                  f"namespace {namespace}", ""]
    batch_name = f"{prefix}Batch{part:03d}"
    trace_modules = sorted({traces[e.contour.box[2:]][0] for e in group})
    body = ["import ProjectionFourierBox", "import LowerAspect13Box", f"import {arithmetic_name}",
            *(f"import {module}" for module in trace_modules), "", *common,
            f"open {ARITH} OpenMathResearch.IntermediateMinorPoles", f"namespace {namespace}", ""]
    for e in group:
        i = f"{e.index:03d}"
        b = e.region
        a,k,lo,hi = e.contour.box
        margin, cap, phase = (f"({x}:ℚ)" for x in (e.margin,e.cap,e.phase))
        minor = f"minor{i}"
        bterm = f"(⟨{b.first},{b.last},{a},{k},{lo},{hi}⟩ : ProjectionBox)"
        arithmetic.append(f"""def {minor} : Box := ⟨{a},{k},{lo//2},{(hi+1)//2}⟩
theorem residue{i} : Box.checksAt {b.first} {aspect} 4 {minor} = true := by decide +kernel
theorem scalar{i} : (0 ≤ {margin} ∧ 1/(1+Box.lowerTaylor {margin}) < {cap}) ∧
    projectionPhase {a} {k} {lo} ≤ {phase} ∧ 0 < 1-{phase}^2/2 ∧
    ({minor}.sumMinorCapsAt {b.first} {aspect} 4+{cap})^2+
    ({minor}.sumWeightedMinorCapsAt {b.first} {aspect} 4+2*{cap})^2 < (1-{phase}^2/2)^2 := by
  decide +kernel
""")
        trace, chunks, c1 = traces[lo,hi]
        costs = f"({c1} :: ([{', '.join(chunks)}] : List (List ℕ)).flatten)"
        box = f"contour{i}"
        weights = f"weights{i}"
        factors = amplitude.natural_list(amplitude.radius_factors(a,k))
        body.append(f"""private def {box} : ScalarBox := ⟨{lo},{hi},{a},{k},{e.contour.radius},{e.contour.tick},0⟩
private def {weights} : List ℕ := {factors}
private theorem amplitude{i} : contourBoxChecksAt {margin} {b.first} {aspect} (183/20) {box} {c1}
    {costs} {weights} = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem leaf{i} (frequency : AllFrequencies) : {bterm}.Sound {aspect} := by
  refine projection_fourier_box (b:={bterm}) (aspect:={aspect}) (m:={minor}) (margin:={margin}) (cap:={cap}) (z:={phase})
    (by decide) (by decide) (by decide) (by unfold Box.Admissible; decide +kernel)
    (by decide) (by decide) residue{i}
    scalar{i}.1 scalar{i}.2.1 scalar{i}.2.2 ?_
  intro k n s hcontains haspect hs hphase
  obtain ⟨hfirst,_,hkLo,hkHi,hsLo,hsHi⟩ := hcontains
  change {a} ≤ k at hkLo
  change k ≤ {k} at hkHi
  exact contour_box_leaf_at (loss:=183/20) (margin:={margin}) (sizeFloor:={b.first}) (aspect:={aspect})
    (box:={box}) (factors:={weights}) rfl {trace}.initial {trace}.certifiedTrace
    (by decide +kernel) amplitude{i} (Nat.le_trans (by decide) hkLo) (Nat.le_trans hkHi (by decide)) hkLo hkHi hfirst haspect hs hsLo hsHi hphase
    (by decide +kernel) (by decide +kernel) frequency
""")
    for module, content in [(arithmetic_name,arithmetic),(batch_name,body)]:
        (output / f"{module}.lean").write_text("\n".join([*content,f"end {namespace}",""]))
    return batch_name


def generate(aspect, output, limit=None):
    prefix, slab, entries = leaf_data(aspect)
    if limit is not None:
        entries = entries[:limit]
    output.mkdir(parents=True,exist_ok=True)
    traces = amplitude.emit_height_traces(output,[e.contour for e in entries],slab)
    names = [emit_batch(output,aspect,prefix,j//BATCH_SIZE,entries[j:j+BATCH_SIZE],traces)
             for j in range(0,len(entries),BATCH_SIZE)]
    (output/f"{prefix}.lean").write_text("".join(f"import {name}\n" for name in names))
    print(f"Aspect {aspect}: {len(entries)} Fourier leaves, {len(traces)} distinct height intervals, "
          f"{len(names)} batches",flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("--aspects",type=int,nargs="+",choices=BANDS,default=list(BANDS))
    parser.add_argument("--limit",type=int,help="generate a pilot prefix only")
    args=parser.parse_args()
    if args.limit is not None and args.limit<1:
        parser.error("the pilot limit must be positive")
    for x in args.aspects:
        generate(x,args.output,args.limit)
