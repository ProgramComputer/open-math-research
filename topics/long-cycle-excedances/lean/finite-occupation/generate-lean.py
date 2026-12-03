"""Generate Lean's finite row, endpoint and literal interlacing declarations."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
BASE = runpy.run_path(str(HERE.parent / "finite-two-cycle-prefix/generate.py"))


def module_header(imports):
    return "\n".join(f"import {name}" for name in imports) + """

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
"""


def numerical(k, pairs, output):
    width = max(w for _, _, records in pairs for *_, w, _ in records)
    if any(not w for _, _, records in pairs for *_, w, _ in records):
        raise ValueError("A full row is required by this input")
    last = max(n for n, _, _ in pairs)+1
    table = BASE["prefixes"](k, last, width)
    body = [module_header(["FinitePrefixIntervalArithmetic"]), f"""
namespace FiniteOccupationDataK{k}
open OpenMathResearch.LongCycleExcedances.FinitePrefix

structure Window where
  lower : Nat
  upper : Nat
  bits : Nat
  width : Nat

def row (n : Nat) : List Nat :=
  if n < {k} then [] else
{BASE["expression"](table, k, last, "    ")}
"""]
    for n, e, records in pairs:
        if [r[0] for r in records] != list(range(e-1)):
            raise ValueError(f"Unexpected window rank sequence at {(k,n)}")
        body.append(f"def window{n} (i : Nat) : Window :=\n  match i with")
        for i, a, ae, b, be, w, _ in records:
            bits = max(ae, be)
            body.append(f"  | {i} => ⟨{a << (bits-ae)}, {b << (bits-be)}, {bits}, {w}⟩")
        body.append(f"""  | _ => ⟨0, 0, 0, 0⟩

theorem signs{n} : ∀ i : Fin {e-1},
    let x := window{n} i.val
    let p := (row {n}).take x.width
    let q := (row {n+1}).take x.width
    intervalOK {n} p x.lower x.lower x.bits (decide (i.val%2=1)) = true ∧
    intervalOK {n} p x.upper x.upper x.bits (!(decide (i.val%2=1))) = true ∧
    intervalOK {n+1} q x.lower x.lower x.bits (decide ((i.val+1)%2=1)) = true ∧
    intervalOK {n+1} q x.upper x.upper x.bits (decide ((i.val+1)%2=1)) = true := by decide +kernel
""")
    body.append(f"end FiniteOccupationDataK{k}\n")
    (output / f"FiniteOccupationDataK{k}.lean").write_text("\n".join(body))
    return width, last


def fence(n, e):
    t = Fraction(e, n)
    m = (16*(1/t-Fraction(7,2)*t)*10**9/Fraction(693147181)).__floor__()
    M = (16*(1/t-3*t)*10**9/Fraction(693147180)).__ceil__()
    if m <= 0 or 7*e > n:
        raise ValueError((n,e))
    # Same lower fence used by the generator. The upper fence can be one.
    d = (M+15)//16+10
    limit = 1 << (16*d-M)
    lo, hi = 0, 1 << d
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**16 < limit:
            lo = mid
        else:
            hi = mid
    if lo <= 0:
        raise ValueError((n,e))
    return e, n, m, M, lo, d, 1, 0


def cutoff_range(k, sizes):
    intervals = []
    for n in sorted(sizes):
        if intervals and intervals[-1][1]+1 == n:
            intervals[-1][1] = n
        else:
            intervals.append([n,n])
    domain = " ∨ ".join(f"({a} ≤ n ∧ n ≤ {b})" for a,b in intervals)
    body = [f"""theorem original_pairs {{n : ℕ}} (bounds : {domain}) :
    StrictNegativeInterlacing (enumerator n {k}).divX (enumerator (n+1) {k}).divX (n-2) ∧
    WeakRealInterlacing (enumerator n {k}) (enumerator (n+1) {k}) := by"""]
    if len(intervals) > 1:
        body.append("  rcases bounds with " + " | ".join("bounds" for _ in intervals))
    for a,b in intervals:
        prefix = "    " if len(intervals)>1 else "  "
        body.append(("  · " if len(intervals)>1 else "  ") + "obtain ⟨hfirst,hlast⟩ := bounds")
        if a==b:
            body.append(prefix + f"have equal : n = {a} := by omega")
            body.append(prefix + "subst n")
            body.append(prefix + f"exact original_pair_{a}")
        else:
            body.append(prefix + "interval_cases n")
            body.extend(prefix + f"· exact original_pair_{n}" for n in range(a,b+1))
    body.append("#print axioms original_pairs\n")
    return "\n".join(body)


def proof(k, pairs, roster, width, last, output):
    slabs = sorted({roster[k,n][2] for n, _, _ in pairs})
    body = [module_header(["Mathlib.Tactic.IntervalCases", "FinitePrefixPhaseWindows", "OriginalSmallOccupationPhaseTail",
        "ExactInsertionTable", f"FiniteOccupationDataK{k}",
        *(f"OccupationSlab{900+i:03d}" for i in slabs)]), f"""
noncomputable section
namespace RepositoryQuotientAudit.FiniteOccupationCutoff{k}
open LongCycles LongCycleFinite Real
open OpenMathResearch.LongCycleExcedances FinitePrefix FiniteSigns TruncatedRows OccupationCertificate
open FiniteOccupationDataK{k}

private theorem seed_checked : ∀ i : Fin {width},
    exactListRead (row {k}) i.val = compactCycleWeight {k} i.val := by decide +kernel

private theorem recurrence_checked : ∀ m : Fin {last-k}, ∀ i : Fin {width},
    exactListRead (row ({k}+m.val+1)) i.val =
      exactListStep {k} ({k}+m.val) (exactListRead (row {k}))
        (row ({k}+m.val)) (row ({k}+m.val+1-{k})) i.val := by decide +kernel

private theorem known_prefix {{n : ℕ}} (hn : n ≤ {last}) {{i : ℕ}} (hi : i < {width}) :
    exactListRead (row n) i = originalReducedCount n {k} i := by
  apply exactListTable_reads (width:={width}) (limit:={last}) (by decide) row
  · intro m hm j _
    simp [row,hm,exactListRead]
  · exact fun j hj => seed_checked ⟨j,hj⟩
  · intro m hm hM j hj
    have h := recurrence_checked ⟨m-{k},by omega⟩ ⟨j,hj⟩
    have he : {k}+(m-{k})=m := by omega
    simp only [he] at h
    rw [h,exactListStep_eq,exactListStep_eq]
    cases j with
    | zero => rfl
    | succ j =>
      simp only [positiveStep]
      congr 2
      apply Finset.sum_congr rfl
      intro t ht
      rw [seed_checked ⟨t,by have := Finset.mem_range.mp ht; omega⟩]
  · exact hn
  · exact hi

private theorem known_original_prefix {{n w : ℕ}} (hn : n ≤ {last})
    (hw : w ≤ {width}) (i : ℕ) (hi : i < ((row n).take w).length) :
    (coefficient ((row n).take w) i:ℝ) = (canonicalReducedRow n {k}).coeff i := by
  have hi' : i < w := by
    rw [List.length_take] at hi
    omega
  change (((row n).take w)[i]?.getD 0 : ℝ) = (canonicalReducedRow n {k}).coeff i
  rw [List.getElem?_take_of_lt hi']
  change (exactListRead (row n) i:ℝ) = (canonicalReducedRow n {k}).coeff i
  rw [known_prefix hn (by omega),originalReducedCount_eq]
"""]
    for n, e, records in pairs:
        rank, v, scalar = roster[k,n]
        if rank != e:
            raise ValueError((k,n,rank,e))
        vals = ", ".join(str(v) for v in fence(n,e))
        body.append(f"""private def fence{n} : AngularFence := ⟨{vals}⟩

private theorem window_bounds{n} : ∀ i : Fin {e-1}, let x := window{n} i.val
    0 < x.lower ∧ x.lower < x.upper ∧ x.width ≤ {width} ∧
    x.upper*2^fence{n}.d ≤ fence{n}.l*2^x.bits := by decide +kernel

private theorem window_order{n} : ∀ i j : Fin {e-1}, i < j →
    let a := window{n} i.val
    let b := window{n} j.val
    a.upper*2^b.bits < b.lower*2^a.bits := by decide +kernel

theorem original_pair_{n} :
    StrictNegativeInterlacing (enumerator {n} {k}).divX (enumerator {n+1} {k}).divX ({n}-2) ∧
    WeakRealInterlacing (enumerator {n} {k}) (enumerator {n+1} {k}) := by
  let l (i : ℕ) := dyadicModulus (window{n} i).lower (window{n} i).bits
  let u (i : ℕ) := dyadicModulus (window{n} i).upper (window{n} i).bits
  apply original_occupation_interlacing_of_phase_tail (n:={n}) (k:={k}) (e:={e}) (v:={v}) (G:=10000000)
    Row{900+scalar:03d}.certificate (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) l u
  · intro i hi
    let idx : Fin {e-1} := ⟨i,hi⟩
    obtain ⟨hpos,hord,hw,hcap⟩ := window_bounds{n} idx
    have hp := known_original_prefix (n:={n}) (by decide) hw
    have hq := known_original_prefix (n:={n+1}) (by decide) hw
    refine ⟨div_pos (by exact_mod_cast hpos) (by positivity),
      dyadic_before_phase_entrance (by decide) fence{n} (by decide +kernel) (by decide) hcap, ?_⟩
    exact original_phase_window_of_prefix_signs (n:={n}) (k:={k}) (i:=i) (by decide) _ _ hord hp hq
      (signs{n} idx).1 (signs{n} idx).2.1 (signs{n} idx).2.2.1 (signs{n} idx).2.2.2
  · intro i j hij hj
    let ii : Fin {e-1} := ⟨i,hij.trans hj⟩
    let jj : Fin {e-1} := ⟨j,hj⟩
    have h := window_order{n} ii jj hij
    unfold u l dyadicModulus
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    exact_mod_cast h

#print axioms original_pair_{n}
""")
    body.append(cutoff_range(k, [n for n,e,_ in pairs]))
    body.append(f"end RepositoryQuotientAudit.FiniteOccupationCutoff{k}\n")
    (output / f"FiniteOccupationCutoff{k}.lean").write_text("\n".join(body))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("windows", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--roster", type=Path, default=HERE / "phase-entrances.json")
    args = parser.parse_args()
    rows = json.loads(args.roster.read_text())
    roster = {(k,n):(e,v,i) for k,n,e,v,i in rows}
    groups = {}
    for k,n,e,records in json.loads(args.windows.read_text()):
        groups.setdefault(k, []).append((n,e,records))
    if not groups:
        raise ValueError("Empty finite proof plan")
    args.output.mkdir(parents=True, exist_ok=True)
    for k,pairs in sorted(groups.items()):
        width,last = numerical(k, pairs, args.output)
        proof(k, pairs, roster, width, last, args.output)


if __name__ == "__main__":
    main()
