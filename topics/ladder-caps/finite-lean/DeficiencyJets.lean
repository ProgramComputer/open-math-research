import Deficiency
import LaguerreCriterion

namespace LadderMark

open Polynomial

def initialDJ (a b : ℤ) (K : ℕ) : JetTable :=
  tabulate K fun dst d => ((startWeights dst).map fun w =>
    if d = 1-w.1 then jmonomial a b w.2 (1,0,0) else 0).sum

def advanceDJ (a b : ℤ) (K : ℕ) (u : JetTable) : JetTable :=
  tabulate K fun dst d => (stages.map fun src =>
    ((stepWeights src dst).map fun w =>
      if 3-w.1 ≤ d then jmonomial a b w.2 (lookup u src (d-(3-w.1))) else 0).sum).sum

def tableDJ (a b : ℤ) (K : ℕ) : ℕ → JetTable
  | 0 => initialDJ a b K
  | n + 1 => advanceDJ a b K (tableDJ a b K n)

theorem lookup_tableDJ (a b : ℤ) (hb : b ≠ 0) (K n : ℕ) (s : Stage)
    {d : ℕ} (hd : d ≤ K) :
    JetRep a b (jetScale b (n + 1)) (lookup (tableDJ a b K n) s d)
      (rowD (X : ℝ[X]) n s d) := by
  induction n generalizing s d with
  | zero =>
    rw [tableDJ, initialDJ, lookup_tabulate K _ s hd, rowD, jetScale]
    apply jetRep_list_sum
    intro w hw
    split
    · simpa [jetScale] using jetRep_monomial hb (jetRep_one a b) (start_closed_le s hw)
    · exact jetRep_zero _ _ _
  | succ n ih =>
    rw [tableDJ, advanceDJ, lookup_tabulate K _ s hd, rowD, jetScale]
    apply jetRep_list_sum
    intro src _
    apply jetRep_list_sum
    intro w hw
    split
    · exact jetRep_monomial hb (ih src ((Nat.sub_le ..).trans hd)) (step_closed_le src s hw)
    · exact jetRep_zero _ _ _

theorem readMarkedDJ_rep (a b : ℤ) (hb : b ≠ 0) (K n : ℕ) {d : ℕ} (hd : d ≤ K) :
    JetRep a b (jetScale b (n + 2)) (readMarkedJ a b (tableDJ a b K n) d)
      (markedD (X : ℝ[X]) n d) := by
  rw [readMarkedJ, markedD, show n + 2 = (n + 1) + 1 by omega, jetScale]
  apply jetRep_list_sum
  intro s _
  apply jetRep_list_sum
  intro w hw
  exact jetRep_monomial hb (lookup_tableDJ a b hb K n s hd) (finish_closed_le s hw)

def finishCappedDJ (a b : ℤ) (s n : ℕ) (u : JetTable) (v : List Jet) : Jet :=
  jscale (b*b*b) (readFreeJ v) - jmulX a b
    (∑ d ∈ Finset.range (3*n + 1 - s), readMarkedJ a b u d)

def cappedDJ (a b : ℤ) (K s n : ℕ) : Jet :=
  finishCappedDJ a b s n (tableDJ a b K n) (freeTableJ a b n)

theorem cappedDefJet_rep (a b : ℤ) (hb : b ≠ 0) (K s n : ℕ)
    (hK : 3*n + 1 - s ≤ K+1) :
    JetRep a b ((b : ℝ) * jetScale b (n+2)) (cappedDJ a b K s n)
      (cappedTransfer s n) := by
  rw [cappedDJ, finishCappedDJ, cappedTransfer, marked_tail_eq_deficiency]
  apply jetRep_sub
  · simpa [show n + 2 = (n + 1) + 1 by omega, jetScale, pow_two, mul_assoc] using
      jetRep_scale (c := b*b*b) (readFreeJ_rep a b hb n)
  · apply jetRep_mulX hb
    apply jetRep_finset_sum
    intro d hd
    exact readMarkedDJ_rep a b hb _ n (by have := Finset.mem_range.mp hd; omega)

theorem cappedTransfer_nonsplit_of_defCheck (a b : ℤ) (hb : b ≠ 0) (K s n : ℕ)
    (hK : 3*n + 1 - s ≤ K+1) (h : jlaguerre (cappedDJ a b K s n) < 0) :
    ¬ (cappedTransfer s n).Splits := by
  intro hs
  exact not_lt_of_ge (real_split_laguerre _ hs (point a b))
    (negative_of_jetRep (cappedDefJet_rep a b hb K s n hK) h)

end LadderMark
