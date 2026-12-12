import LadderMarkCoefficients
import LadderJet

namespace LadderMark

open Polynomial

abbrev JetTable := List (List Jet)

def lookup (u : JetTable) (s : Stage) (k : ℕ) : Jet :=
  ((u[s.idx]?.getD [])[k]?).getD 0

def tabulate (K : ℕ) (f : Stage → ℕ → Jet) : JetTable :=
  stages.map fun s => (List.range (K + 1)).map (f s)

theorem lookup_tabulate (K : ℕ) (f : Stage → ℕ → Jet) (s : Stage) {k : ℕ}
    (hk : k ≤ K) : lookup (tabulate K f) s k = f s k := by
  simp [lookup, tabulate, List.getElem?_map, stages_getElem?_idx,
    List.getElem?_range (Nat.lt_succ_of_le hk)]

def initialJ (a b : ℤ) (K : ℕ) : JetTable :=
  tabulate K fun dst k => ((startWeights dst).map fun w =>
    if k = w.1 then jmonomial a b w.2 (1,0,0) else 0).sum

def advanceJ (a b : ℤ) (K : ℕ) (u : JetTable) : JetTable :=
  tabulate K fun dst k => (stages.map fun src =>
    ((stepWeights src dst).map fun w =>
      if w.1 ≤ k then jmonomial a b w.2 (lookup u src (k - w.1)) else 0).sum).sum

def tableJ (a b : ℤ) (K : ℕ) : ℕ → JetTable
  | 0 => initialJ a b K
  | n + 1 => advanceJ a b K (tableJ a b K n)

def readMarkedJ (a b : ℤ) (u : JetTable) (k : ℕ) : Jet :=
  (stages.map fun s =>
    ((finishWeights s).map fun w => jmonomial a b w.2 (lookup u s k)).sum).sum

def jetScale (b : ℤ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (b : ℝ)^2 * jetScale b n

theorem lookup_tableJ (a b : ℤ) (hb : b ≠ 0) (K n : ℕ) (s : Stage)
    {k : ℕ} (hk : k ≤ K) :
    JetRep a b (jetScale b (n + 1)) (lookup (tableJ a b K n) s k)
      (rowC (X : ℝ[X]) n s k) := by
  induction n generalizing s k with
  | zero =>
    rw [tableJ, initialJ, lookup_tabulate K _ s hk, rowC, jetScale]
    apply jetRep_list_sum
    intro w hw
    split
    · simpa [jetScale] using jetRep_monomial hb (jetRep_one a b) (start_closed_le s hw)
    · exact jetRep_zero _ _ _
  | succ n ih =>
    rw [tableJ, advanceJ, lookup_tabulate K _ s hk, rowC, jetScale]
    apply jetRep_list_sum
    intro src _
    apply jetRep_list_sum
    intro w hw
    split
    · exact jetRep_monomial hb (ih src ((Nat.sub_le ..).trans hk)) (step_closed_le src s hw)
    · exact jetRep_zero _ _ _

theorem readMarkedJ_rep (a b : ℤ) (hb : b ≠ 0) (K n : ℕ) {k : ℕ} (hk : k ≤ K) :
    JetRep a b (jetScale b (n + 2)) (readMarkedJ a b (tableJ a b K n) k)
      (markedC (X : ℝ[X]) n k) := by
  rw [readMarkedJ, markedC, show n + 2 = (n + 1) + 1 by omega, jetScale]
  apply jetRep_list_sum
  intro s _
  apply jetRep_list_sum
  intro w hw
  exact jetRep_monomial hb (lookup_tableJ a b hb K n s hk) (finish_closed_le s hw)

end LadderMark
