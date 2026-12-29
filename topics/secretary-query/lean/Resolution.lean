import Guarantee
import Sampling

noncomputable section
namespace Query

theorem strict : 1 / Real.exp 1 < 9197/25000 := by
  apply (div_lt_iff₀ (Real.exp_pos 1)).mpr
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 by norm_num) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem resolution : Claim := by
  exact ⟨strict,p,policy,pp,by norm_num [p],sampling,lower⟩

#print axioms resolution
end Query
end
