"""Generate direct original window proofs on the fixed short-pair roster."""

import argparse
from collections import defaultdict
from hashlib import sha256
from io import BytesIO
import gzip
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import runpy

HERE = Path(__file__).resolve().parent
DYADIC = HERE.parents[1] / "finite-prefix/dyadic-windows"
BASE = runpy.run_path(str(DYADIC / "generate.py"))
VERIFY = runpy.run_path(str(DYADIC / "verify.py"))

HEADER = """set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
"""


def data(k, sizes, rows, windows):
    table = [list(map(int,rows[n])) for n in range(k,max(sizes)+2)]
    out = [f"""import ActiveSignArithmetic

{HEADER}
namespace FiniteResidualDataK{k}
open OpenMathResearch.LongCycleExcedances.FiniteSigns

def rowTable : List (List Nat) := [
  {",\n  ".join(map(str,table))}
]

def row (n : Nat) : List Nat := if n < {k} then [] else (rowTable[n-{k}]?).getD []
"""]
    for n in sorted(set(sizes) | {n+1 for n in sizes}):
        out.append(f"theorem shape{n} : rowShapeOK (row {n}) = true := by decide +kernel")
    for n in sizes:
        rows_text = ",\n  ".join(
            f"⟨⟨{a},{ae},0,{n-1},0,{n}⟩, ⟨{b},{be},0,{n-1},0,{n}⟩⟩"
            for _,a,ae,b,be in windows[n])
        out.append(f"""
def windows{n} : List ActiveWindow := [
  {rows_text}
]
theorem length{n}_ok : windows{n}.length = ({n}-2)/2 := by decide
theorem windows{n}_ok : activeWindowBlockOK 0 (row {n}) (row {n+1}) windows{n} = true := by decide +kernel
theorem join{n}_ok : activeAdjacentOK windows{n} = true := by decide +kernel
""")
        if n%2:
            out.append(f"""theorem center{n}_ok : activeSignOK (odd (({n}-2)/2+1)) (row {n+1}) 1 0 0 {n} =
  true := by decide +kernel
""")
    out.append(f"end FiniteResidualDataK{k}\n")
    return "\n".join(out)


def proof(k, sizes, weight):
    last = max(sizes)+1
    width = last-1
    out = [f"""import ActiveHalfAxis
import ShortInsertion
import FiniteResidualDataK{k}

{HEADER}
namespace RepositoryQuotientAudit.FiniteResidualCutoff{k}
open LongCycles LongCycleFinite
open OpenMathResearch.LongCycleExcedances.FiniteSigns
open FiniteResidualDataK{k}

private def weight : List ℕ := {list(map(int,weight))}

private theorem weight_eq : exactListRead weight = compactCycleWeight {k} := by
  have h : descentCoeffs {k-1} = weight.map Int.ofNat := by decide +kernel
  funext i
  simp only [compactCycleWeight, exactListRead, show ({k}:ℕ)-1={k-1} from rfl, h, List.getElem?_map]
  cases weight[i]? <;> simp

private theorem insertion_checks : ∀ m : Fin {last-k}, ∀ i : Fin {width},
    exactListRead (row ({k}+m.val+1)) i.val =
      shortExactStep {k} ({k}+m.val) (exactListRead weight) (row ({k}+m.val))
        (row ({k}+m.val+1-{k})) i.val := by decide +kernel

private theorem known_row {{n : ℕ}} (h₀ : {k}≤n) (h₁ : n≤{last}) (hl : (row n).length≤{width}) :
    ofCoeffs ((row n).map Int.ofNat)=(enumerator n {k}).divX := by
  apply ofCoeffs_eq_original_of_reads (by decide) h₀ (by omega) (row n) hl
  apply exactListTable_reads (k:={k}) (limit:={last}) (by decide) row
  · intro m hm i _
    simp [row,hm,exactListRead]
  · intro i _
    rw [←weight_eq]
    rfl
  · intro m hm hM i hi
    have hc := insertion_checks ⟨m-{k},by omega⟩ ⟨i,hi⟩
    have he : {k}+(m-{k})=m := by omega
    simpa only [he,shortExactStep_eq {k} _ (exactListRead weight)
      (fun j hj => by rw [weight_eq]; exact compactCycleWeight_support {k} j (by decide) hj),weight_eq] using hc
  · exact h₁
"""]
    for n in sizes:
        center = (f"exact fun _ => center{n}_ok" if n%2 else
                  f"exact fun ho => False.elim ((by decide : ¬ Odd (({n}:ℕ)-2)) ho)")
        out.append(f"""
theorem original_pair_{n} :
    StrictNegativeInterlacing (enumerator {n} {k}).divX (enumerator {n+1} {k}).divX ({n}-2) ∧
    WeakRealInterlacing (enumerator {n} {k}) (enumerator {n+1} {k}) := by
  apply original_strict_and_weak_of_active_windows (by decide : 2≤{k}) (by decide : {k}≤{n})
    (row {n}) (row {n+1}) (known_row (by decide) (by decide) (by decide))
    (known_row (by decide) (by decide) (by decide)) shape{n} shape{n+1} windows{n}
    length{n}_ok windows{n}_ok join{n}_ok 0 {n}
  {center}

#print axioms original_pair_{n}
""")
    out.append(f"end RepositoryQuotientAudit.FiniteResidualCutoff{k}\n")
    return "\n".join(out)


def aggregate(roster):
    imports = "\n".join(f"import FiniteResidualCutoff{k}" for k in roster)
    groups = "\n".join(f"  | {k} => {sizes}" for k,sizes in roster.items())
    cases = []
    for k,sizes in roster.items():
        cases.extend([
            f"  · have hs : {min(sizes)} ≤ n ∧ n ≤ {max(sizes)} := by",
            f"      simp [finiteResidualOldSizes] at h",
            f"      omega",
            "    obtain ⟨hlo,hhi⟩ := hs",
            "    interval_cases n",
        ])
        cases.extend(
            f"    · exact FiniteResidualCutoff{k}.original_pair_{n}" if n in sizes
            else "    · simp [finiteResidualOldSizes] at h"
            for n in range(min(sizes),max(sizes)+1))
    return f"""{imports}
import Mathlib.Tactic.IntervalCases

{HEADER}
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite

def finiteResidualOldSizes (k : ℕ) : List ℕ :=
  match k with
{groups}
  | _ => []

theorem original_short_finite_residual {{n k : ℕ}} (hk : {min(roster)} ≤ k) (hK : k ≤ {max(roster)})
    (h : n ∈ finiteResidualOldSizes k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  interval_cases k
{chr(10).join(cases)}

#print axioms original_short_finite_residual
end RepositoryQuotientAudit
"""


def build(output):
    roster = defaultdict(list)
    for k,n in json.loads((HERE / "pairs.json").read_text()):
        roster[k].append(n)
    manifest = {}
    stream = []
    with TemporaryDirectory() as temporary:
        compressed = Path(temporary) / "direct.jsonl.gz"
        for k,sizes in sorted(roster.items()):
            sizes.sort()
            spool = BytesIO()
            BASE["generate"](k,min(sizes),max(sizes),spool)
            raw = spool.getvalue()
            compressed.write_bytes(gzip.compress(raw,mtime=0))
            independent = VERIFY["check"](compressed,k,min(sizes),max(sizes))
            print("Independent rational replay",independent,flush=True)
            windows = defaultdict(list)
            for line in raw.splitlines():
                n,*record = json.loads(line)
                if n in sizes:
                    windows[n].append(record)
                    stream.append([k,n,*record])
            for n in sizes:
                if [i for i,*_ in windows[n]] != list(range((n-2)//2)):
                    raise ValueError(f"Incomplete root list at {(k,n)}")
            rows = BASE["insertion_rows"](k,max(sizes)+1)
            for module,source in [(f"FiniteResidualDataK{k}",data(k,sizes,rows,windows)),
                                  (f"FiniteResidualCutoff{k}",proof(k,sizes,rows[k]))]:
                (output / (module+".lean")).write_text(source)
                manifest[module] = sha256(source.encode()).hexdigest()
    joined = aggregate(dict(sorted(roster.items())))
    (output / "FiniteResidualRange.lean").write_text(joined)
    manifest["FiniteResidualRange"] = sha256(joined.encode()).hexdigest()
    (output / "windows.json").write_text(json.dumps(stream,separators=(",",":"))+"\n")
    (output / "sources.json").write_text(json.dumps(manifest,sort_keys=True,indent=2)+"\n")
    print("Pairs",sum(map(len,roster.values())),"retained windows",len(stream),flush=True)
    return manifest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    build(args.output)
