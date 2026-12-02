import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real

/-- A bound on each finite tail controls the actual real part and proves
summability of the entire series, including its free first mode. -/
theorem two_cycle_first_mode {f : ℕ → ℂ} {E : ℝ}
    (h : ∀ N, (∑ i ∈ range N, ‖f (i+1)‖) ≤ E) :
    Summable f ∧ |(∑' i, f i).re - (f 0).re| ≤ E := by
  have norms := summable_of_sum_range_le (fun i => norm_nonneg (f (i+1))) h
  have tail := norms.of_norm
  have full : Summable f := (summable_nat_add_iff 1).mp tail
  have tsumBound := Real.tsum_le_of_sum_range_le (fun i => norm_nonneg (f (i+1))) h
  have hsplit := full.sum_add_tsum_nat_add 1
  rw [sum_range_one] at hsplit
  refine ⟨full,?_⟩
  rw [←hsplit,Complex.add_re,add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm norms).trans tsumBound)

/-- The real part of the principal unprojected and projected factors. -/
theorem two_cycle_principal_power (θ : ℝ) (m : ℕ) :
    ((((cos θ:ℂ)+Complex.I*(sin θ:ℂ))⁻¹)^m).re = cos ((m:ℝ)*θ) := by
  have unit : ((cos θ:ℂ)+Complex.I*(sin θ:ℂ)) = Complex.exp ((θ:ℂ)*Complex.I) := by
    rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,mul_comm Complex.I]
  rw [unit,←Complex.exp_neg,←Complex.exp_nat_mul]
  have h : (m:ℂ)* -((θ:ℂ)*Complex.I) = ((-((m:ℝ)*θ):ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [h,Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos]
  simp only [Complex.add_re,Complex.mul_I_re,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,Real.cos_neg]

#print axioms two_cycle_first_mode
#print axioms two_cycle_principal_power
end OpenMathResearch.LongCycleExcedances
