import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Bansal, Dürr, Nguyen Kim Thang and Vásquez, "The local-global conjecture
for scheduling with non-linear cost", arXiv:1304.6188v5, Conjecture 1.
This file specifies the question independently of the proof.
-/

namespace PowerOrder

/-- Occurrences in the schedule distinguish jobs even if their parameters coincide. -/
structure Job where
  time : ℝ
  weight : ℝ
  pos : 0 < time
  nonneg : 0 ≤ weight

/-- Weighted power cost of a schedule starting at time `t`, with exponent `p`. -/
noncomputable def cost (p t : ℝ) : List Job → ℝ
  | [] => 0
  | k :: ks => k.weight * (t + k.time) ^ p + cost p (t + k.time) ks

/-- Strict adjacent comparison at every start time, as in equation (2).
Comparing costs directly also handles zero weights without division. -/
def Local (p : ℝ) (i j : Job) : Prop :=
  ∀ t : ℝ, 0 ≤ t → cost p t [i, j] < cost p t [j, i]

/-- In any instance containing the two jobs, no schedule placing the designated
occurrence of `j` before that of `i` is optimal. -/
def Global (p : ℝ) (i j : Job) : Prop :=
  ∀ A B C : List Job, ∃ S : List Job, S.Perm (A ++ j :: (B ++ i :: C)) ∧
    cost p 0 S < cost p 0 (A ++ j :: (B ++ i :: C))

/-- The local-global conjecture, including ties in job parameters. -/
def Claim : Prop :=
  ∀ p : ℝ, 0 < p → ∀ i j : Job, Local p i j ↔ Global p i j

end PowerOrder
