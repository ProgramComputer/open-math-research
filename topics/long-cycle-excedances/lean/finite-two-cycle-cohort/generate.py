"""Emit one quantified cutoff certificate for the finite two-cycle range."""
from argparse import ArgumentParser
from pathlib import Path
from runpy import run_path

source_path = Path(__file__).resolve().parent.parent / 'finite-two-cycle-prefix/generate.py'
source = run_path(str(source_path))


def group_numeric(k, first, last, stem="FiniteTwoCycle"):
    table = source['prefixes'](k, last+1, 8)
    top = f'''import FiniteTwoCycleWindows

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace {stem}DataK{k}
open OpenMathResearch.LongCycleExcedances.FinitePrefix

def row (n : Nat) : List Nat :=
  if n < {k} then [] else
{source['expression'](table, k, last+1, "    ")}
'''
    bodies = [top, '\ndef certificate (n : Nat) : Nat × List Window :=\n  match n with']
    for n in range(first,last+1):
        rank, cert = source['windows'](table[n],table[n+1],n)
        assert len(cert)==rank
        m = 69*(rank+1)
        seam = (100*n+m-1)//m
        out = []
        for _, a, b in cert:
            bits = max(a.denominator,b.denominator).bit_length()-1
            u, v = int(a*(1<<bits)),int(b*(1<<bits))
            out.append(f'⟨{u}, {v}, {bits}⟩')
        bodies.append(f'  | {n} => ({seam}, [{", ".join(out)}])')
    bodies.append(f'''  | _ => (0, [])

theorem row_width_checked : ∀ m : Fin {last+2-k}, (row ({k}+m.val)).length = 8 := by
  decide +kernel

theorem windows_checked : ∀ m : Fin {last+1-first},
    let n := {first}+m.val
    let (b, windows) := certificate n
    windowsOK n b (row n) (row (n+1)) windows = true := by
  decide +kernel

end {stem}DataK{k}
''')
    return '\n'.join(bodies)


def group_proof(k, first, last, stem="FiniteTwoCycle",
                certificate_module="FiniteTwoCycleCertificate",
                certificate_theorem="original_two_cycle_interlacing_of_checked_windows"):
    return f'''import {certificate_module}
import FiniteTwoCyclePrefixRows
import {stem}DataK{k}

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace RepositoryQuotientAudit.{stem}Cutoff{k}
open LongCycles LongCycleFinite
open OpenMathResearch.LongCycleExcedances FiniteSigns TruncatedRows
open {stem}DataK{k}

private theorem seed_checked : ∀ i : Fin 8,
    exactListRead (row {k}) i.val = compactCycleWeight {k} i.val := by decide +kernel

private theorem recurrence_checked : ∀ m : Fin {last+1-k}, ∀ i : Fin 8,
    exactListRead (row ({k}+m.val+1)) i.val =
      exactListStep {k} ({k}+m.val) (exactListRead (row {k}))
        (row ({k}+m.val)) (row ({k}+m.val+1-{k})) i.val := by decide +kernel

private theorem known_original_prefix {{n : ℕ}} (hn : n ≤ {last+1})
    (hl : (row n).length ≤ 8) :
    ∀ i < (row n).length, (coefficient (row n) i:ℝ) = (canonicalReducedRow n {k}).coeff i := by
  refine original_prefix_of_stored_recurrence (k:={k}) (width:=8) (limit:={last+1}) (by decide) row
    ?_ ?_ ?_ hn hl
  · intro m hm j _
    simp [row,hm,exactListRead]
  · exact fun j hj => seed_checked ⟨j,hj⟩
  · intro m hm hM j hj
    have h := recurrence_checked ⟨m-{k},by omega⟩ ⟨j,hj⟩
    have he : {k}+(m-{k})=m := by omega
    simpa only [he] using h

private theorem row_width {{n : ℕ}} (hn : {k}≤n) (hN : n≤{last+1}) : (row n).length ≤ 8 := by
  have ho := row_width_checked ⟨n-{k}, by omega⟩
  have he : {k}+(n-{k})=n := by omega
  simp only [he] at ho
  omega

theorem original_pairs {{n : ℕ}} (hn : {first}≤n) (hN : n≤{last}) :
    StrictNegativeInterlacing (enumerator n {k}).divX (enumerator (n+1) {k}).divX (n-2) ∧
    WeakRealInterlacing (enumerator n {k}) (enumerator (n+1) {k}) := by
  have test := windows_checked ⟨n-{first},by omega⟩
  have he : {first}+(n-{first})=n := by omega
  simp only [he] at test
  exact {certificate_theorem} (n:=n) (k:={k})
    (by omega) (by omega) (by decide) (by omega) (by omega) (row n) (row (n+1))
    (known_original_prefix (n:=n) (by omega) (row_width (n:=n) (by omega) (by omega)))
    (known_original_prefix (n:=n+1) (by omega) (row_width (n:=n+1) (by omega) (by omega)))
    (certificate n).1 (certificate n).2 test

#print axioms original_pairs
end RepositoryQuotientAudit.{stem}Cutoff{k}
'''

if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('cutoff',type=int)
    parser.add_argument('lower',type=int)
    parser.add_argument('upper',type=int)
    parser.add_argument('--output',type=Path,default=Path('.'))
    args = parser.parse_args()
    k, first, last = args.cutoff,args.lower,args.upper
    assert 192 <= first <= last <= 250 and 2*k <= first and last+1 < 3*k
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/f'FiniteTwoCycleDataK{k}.lean').write_text(group_numeric(k,first,last))
    (args.output/f'FiniteTwoCycleProofK{k}.lean').write_text(group_proof(k,first,last))
