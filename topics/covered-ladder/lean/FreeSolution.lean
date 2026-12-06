import FreeStatement
import FreePositive
import FreeRec
import LadderRoots
import SixConnectivity

namespace Free
open Polynomial OpenMathResearch.OrientedNegativeInterlace

theorem allRows (n : ℕ) :
    ∃ (r : Fin n → ℝ) (s : Fin (n+1) → ℝ),
    CompleteNegativeRoots (poly n) r ∧
    CompleteNegativeRoots (poly (n+1)) s ∧ Oriented r s := by
  have hr : ∀ x : ℝ, Rec x (fun i => (poly i).eval (-x)) := recF
  refine Ladder.root_induction poly bound degree lead zero bound_pos bound_mono
    (boundary poly hr F0 F1 F2 F3) ?_ n
  intro m x hx hb
  exact gap (f := F x) ⟨recF x, F0 x, F1 x, F2 x, F3 x⟩ m hx hb

theorem original : CoveredStatement.claim := by
  intro n _
  obtain ⟨r,s,hr,hs,o⟩ := allRows n
  refine ⟨fun i => -r i, fun i => -s i, hr.1, hs.1,
    fun _ _ h => neg_lt_neg (hr.2.1 h), fun _ _ h => neg_lt_neg (hs.2.1 h),
    fun i => neg_neg_of_pos (hr.2.2.1 i), fun i => neg_neg_of_pos (hs.2.2.1 i),
    hr.2.2.2, hs.2.2.2, fun i => ?_⟩
  exact ⟨neg_lt_neg (o.2 i i.succ rfl), neg_lt_neg (o.1 i i.castSucc rfl)⟩

#print axioms original
#print axioms allRows
#print original
end Free
