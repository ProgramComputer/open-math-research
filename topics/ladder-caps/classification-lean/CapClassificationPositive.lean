import CapClassificationStatement
import Cap2Observations
import Cap3Observations
import CapTwoLadderPositive
import CapTwoLadderProps
import LadderPositive
import LadderProps
import OneRoots
import FourSolution
import FiveSolution

namespace FiniteLadderCap

open Polynomial OpenMathResearch.OrientedNegativeInterlace

private theorem allRows_of_oriented {s : ℕ}
    (h : ∀ n : ℕ, ∃ (r : Fin n → ℝ) (q : Fin (n+1) → ℝ),
      CompleteNegativeRoots (Six.poly s n) r ∧
      CompleteNegativeRoots (Six.poly s (n+1)) q ∧ Oriented r q) :
    AllRows s := by
  intro n _
  obtain ⟨r,q,hr,hq,o⟩ := h n
  refine ⟨fun i => -r i, fun i => -q i, hr.1, hq.1,
    fun _ _ hab => neg_lt_neg (hr.2.1 hab), fun _ _ hab => neg_lt_neg (hq.2.1 hab),
    fun i => neg_neg_of_pos (hr.2.2.1 i), fun i => neg_neg_of_pos (hq.2.2.1 i),
    hr.2.2.2, hq.2.2.2, fun i => ?_⟩
  exact ⟨neg_lt_neg (o.2 i i.succ rfl), neg_lt_neg (o.1 i i.castSucc rfl)⟩

theorem capTwo : AllRows 2 := by
  apply allRows_of_oriented
  let h := Cap2Observed.graph_rows
  refine Ladder.root_induction (Six.poly 2) CapTwoLadder.bound
    (fun i => (CapTwoLadder.props h i).1)
    (fun i => (CapTwoLadder.props h i).2.1)
    (fun i => (CapTwoLadder.props h i).2.2)
    CapTwoLadder.bound_pos CapTwoLadder.bound_mono
    (CapTwoLadder.boundary h) (CapTwoLadder.gap_positive h)

theorem capThree : AllRows 3 := by
  apply allRows_of_oriented
  let h := Cap3Observed.graph_rows
  refine Ladder.root_induction (Six.poly 3) Ladder.bound
    (fun i => (Ladder.props h i).1)
    (fun i => (Ladder.props h i).2.1)
    (fun i => (Ladder.props h i).2.2)
    Ladder.bound_pos Ladder.bound_mono
    (Ladder.boundary h) (Ladder.gap_positive h)

theorem positive (s : ℕ) (hs : 1 ≤ s) (h5 : s ≤ 5) : AllRows s := by
  have hcases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact allRows_of_oriented OneLadder.allRows
  · exact capTwo
  · exact capThree
  · exact allRows_of_oriented Four.allRows
  · exact allRows_of_oriented Five.allRows

#print axioms positive

end FiniteLadderCap
