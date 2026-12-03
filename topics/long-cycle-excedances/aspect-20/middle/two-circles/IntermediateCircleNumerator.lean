import IntermediateTwoCircles

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real

/-- A coefficient box bounds the difference of the logarithmic numerator
at the integration point and the actual principal pole. The variable is in
units of the principal radius. -/
theorem intermediate_normalized_log_difference (k : ℕ) (g : ℕ → ℂ) (c : ℕ → ℝ)
    {B : ℝ} (hg : ∀ j < k, ‖g j‖ ≤ c j)
    {z p : ℂ} (hz : ‖z‖ ≤ B) (hp : ‖p‖ ≤ 1) :
    ‖(∑ j ∈ range k, g j*z^j) - ∑ j ∈ range k, g j*p^j‖ ≤
      ∑ j ∈ range k, c j*(B^j+1) := by
  rw [←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j hj
  rw [←mul_sub,norm_mul]
  have coeff := hg j (mem_range.mp hj)
  apply mul_le_mul coeff _ (norm_nonneg _) ((norm_nonneg _).trans coeff)
  apply (norm_sub_le _ _).trans
  rw [norm_pow,norm_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hz j)
    ((pow_le_pow_left₀ (norm_nonneg _) hp j).trans (by simp))

/-- Transfer a bound on the real log-numerator difference and the
distance to the signed poles to a bound for the actual logistic trace. -/
theorem intermediate_logistic_trace_bound_of_re {s δ M : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (G : ℂ → ℂ) (w p : ℂ) (hG : (G w-G p).re ≤ M)
    (gap : ∀ l : ℤ, δ ≤ ‖w-(⟨s,(2*(l:ℝ)+1)*π⟩:ℂ)‖) :
    ‖Complex.exp (G w)/(1+Complex.exp (w-s))‖ ≤
      (2/δ)*exp M*‖Complex.exp (G p)‖ := by
  have analytic := odd_logistic_denominator_gap (w-s) hδ.le (fun l => by
    have he : (s:ℂ)+(2*(l:ℂ)+1)*π*Complex.I = (⟨s,(2*(l:ℝ)+1)*π⟩:ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [sub_sub,he]
    exact gap l)
  have den : δ/2 ≤ ‖1+Complex.exp (w-s)‖ :=
    (div_le_div_of_nonneg_left hδ.le (by linarith) (by linarith : 1+δ≤2)).trans analytic
  have hnum : ‖Complex.exp (G w)‖ ≤ exp M * ‖Complex.exp (G p)‖ := by
    rw [Complex.norm_exp,Complex.norm_exp,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [Complex.sub_re] at hG
    linarith only [hG]
  rw [norm_div]
  apply (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity : 0<δ/2) den).trans
  apply (div_le_iff₀ (by positivity : 0<δ/2)).mpr
  exact hnum.trans_eq (by field_simp)

/-- A norm bound on the log-numerator difference gives the same
pointwise logistic trace estimate. -/
theorem intermediate_logistic_trace_bound {s δ M : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (G : ℂ → ℂ) (w p : ℂ) (hG : ‖G w-G p‖ ≤ M)
    (gap : ∀ l : ℤ, δ ≤ ‖w-(⟨s,(2*(l:ℝ)+1)*π⟩:ℂ)‖) :
    ‖Complex.exp (G w)/(1+Complex.exp (w-s))‖ ≤
      (2/δ)*exp M*‖Complex.exp (G p)‖ :=
  intermediate_logistic_trace_bound_of_re hδ hδ1 G w p
    ((Complex.re_le_norm _).trans hG) gap

#print axioms intermediate_normalized_log_difference
#print axioms intermediate_logistic_trace_bound_of_re
#print axioms intermediate_logistic_trace_bound
end OpenMathResearch.LongCycleExcedances
