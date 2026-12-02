import RepositoryPrincipalSlab
import PrincipalScaledBudget

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Finset Real OpenMathResearch.LongCycleExcedances CycleProbability

/-- The original principal convolution uses the actual lower row size. Its
angular bounds can be paid at the upper endpoint of the aspect interval. -/
theorem intermediate_principal_head (slab : Fin 9) {j n lower : ℕ}
    (hsize : 10000 ≤ linearSlabX slab*(j+2)) (hhi : n ≤ linearSlabX slab*(j+2))
    (hlo : lower*(j+2) ≤ n) {θ : ℝ} (hS : 0 < sin θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) (A : Finset ℤ) (q : ℕ→ℕ)
    (hq : q 0=linearScale)
    (hrec : ∀ m < 240, ∑ ij ∈ antidiagonal m,
      (ij.1+1)*linearSlabTable slab (ij.1+1)*q ij.2 ≤ (m+1)*q (m+1)*linearScale) :
    doubledPrincipalError j n (originalProbability (j+2)) A θ < principalHeadEstimate lower q := by
  apply original_slab_principal_head_tail slab hsize le_rfl hlo hS _ A q hq hrec
  exact hU.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) (sq_nonneg _))

/-- The amplitude itself is independent of the row index. The original two
lower bounds therefore hold under the cutoff condition for the same slab. -/
theorem intermediate_principal_lower (slab : Fin 9) {j n : ℕ}
    (hsize : 10000 ≤ linearSlabX slab*(j+2)) (hhi : n ≤ linearSlabX slab*(j+2))
    {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2) :
    (if linearSlabX slab ≤ 10 then 54/55 else 6000/12243) < originalScaledPrincipal j θ := by
  have h := hU.trans (mul_le_mul_of_nonneg_right
    (show (n:ℝ) ≤ ((linearSlabX slab*(j+2):ℕ):ℝ) by exact_mod_cast hhi) (sq_nonneg _))
  split_ifs with hs
  · exact original_scaled_principal_low hsize (Nat.mul_le_mul_right (j+2) hs) hS h
  · have hx : linearSlabX slab ≤ 48 := by fin_cases slab <;> norm_num [linearSlabX]
    exact original_scaled_principal_all hsize (Nat.mul_le_mul_right (j+2) hx) hS h

#check intermediate_principal_head
#print axioms intermediate_principal_head
#print axioms intermediate_principal_lower
end RepositoryQuotientAudit
