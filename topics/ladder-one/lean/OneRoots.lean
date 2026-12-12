import OneProperties
import OneGap
import OneBridge
import LadderRoots

namespace OneLadder
open Polynomial OpenMathResearch.OrientedNegativeInterlace

theorem allRows (n : ℕ) :
    ∃ (r : Fin n → ℝ) (s : Fin (n+1) → ℝ),
      CompleteNegativeRoots (P n) r ∧ CompleteNegativeRoots (P (n+1)) s ∧ Oriented r s := by
  apply Ladder.root_induction P bound natDegree_P leadingCoeff_P_pos
    (fun j => by rw [eval_zero_P]; norm_num) bound_pos bound_mono boundary _ n
  intro k y hy hb
  rw [rescale_delta _ _ hy]
  exact mul_pos (sq_pos_of_pos (pow_pos hy _))
    (delta_pos _ _ (by simpa only [one_div] using (one_div_le_one_div_of_le hy hb)))

#print axioms allRows
end OneLadder
