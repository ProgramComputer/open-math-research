import LadderPositive
import LadderRoots
import LadderProps
import PackingRecurrence
import LadderStatement

open Polynomial LadderTwo OpenMathResearch.OrientedNegativeInterlace

namespace Ladder

theorem ladder_rows : Rows packingPolynomial :=
  ⟨packing_zero, packing_one, packing_two, packing_three, packing_four, packing_five, packing_rec⟩

theorem all_ladders (n : ℕ) :
    ∃ (r : Fin n → ℝ) (s : Fin (n+1) → ℝ),
    CompleteNegativeRoots (packingPolynomial n) r ∧
    CompleteNegativeRoots (packingPolynomial (n+1)) s ∧ Oriented r s :=
  root_induction packingPolynomial bound (fun i => (props ladder_rows i).1)
    (fun i => (props ladder_rows i).2.1) (fun i => (props ladder_rows i).2.2)
    bound_pos bound_mono (boundary ladder_rows) (gap_positive ladder_rows) n

theorem set_eq (n : ℕ) :
    LadderStatement.count (packings n emptyFrontier).toFinset = packingPolynomial n := by
  unfold LadderStatement.count packingPolynomial packingSeries
  rw [List.sum_toFinset _ (packings_nodup n emptyFrontier)]
  simp only [pieceCount_eq_flatten_length]

theorem original : LadderStatement.claim := by
  classical
  refine ⟨fun n => (packings n emptyFrontier).toFinset, ?_, ?_⟩
  · intro n p
    rw [List.mem_toFinset]
    exact mem_packings_iff _ _ _
  · intro n _
    obtain ⟨r,s,hr,hs,o⟩ := all_ladders n
    simp only [set_eq]
    refine ⟨fun i => -r i, fun i => -s i, hr.1, hs.1,
      fun _ _ h => neg_lt_neg (hr.2.1 h), fun _ _ h => neg_lt_neg (hs.2.1 h),
      fun i => neg_neg_of_pos (hr.2.2.1 i), fun i => neg_neg_of_pos (hs.2.2.1 i),
      hr.2.2.2, hs.2.2.2, fun i => ?_⟩
    exact ⟨neg_lt_neg (o.2 i i.succ rfl), neg_lt_neg (o.1 i i.castSucc rfl)⟩

#print axioms all_ladders
#print axioms original
#print original
end Ladder
