import FourStatement
import FourGap
import FourRec
import FourDegree
import LadderRoots
import SixConnectivity

namespace Four
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Polynomial OpenMathResearch.OrientedNegativeInterlace

theorem allRows (n : ℕ) :
    ∃ (r : Fin n → ℝ) (s : Fin (n+1) → ℝ),
    CompleteNegativeRoots (Six.poly 4 n) r ∧
    CompleteNegativeRoots (Six.poly 4 (n+1)) s ∧ Oriented r s := by
  refine Ladder.root_induction (Six.poly 4) bound degree lead (fun n => by rw [constant]; norm_num) bound_pos bound_mono
    (boundary F recF F_initial) ?_ n
  intro m x hx hb
  exact Packed.gap (f := F x) ⟨F_initial x, recF x⟩ m hx hb

set_option maxHeartbeats 3000000
theorem original : CapFourStatement.claim := by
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
end Four
