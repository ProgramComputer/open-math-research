import IntermediateCircleNumerator

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real

/-- A real log-numerator bound and a pole-gap budget imply a pointwise
bound with the principal amplitude canceled exactly. -/
theorem intermediate_scaled_logistic_trace_of_re_budget {n : ℕ} {s r R δ M B : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hbudget : (r/((π/r)*δ))*exp M*(r/R)^n ≤ B)
    (G : ℂ → ℂ) (w p : ℂ) (hG : (G w-G p).re ≤ M)
    (gap : ∀ l : ℤ, δ ≤ ‖w-(⟨s,(2*(l:ℝ)+1)*π⟩:ℂ)‖) :
    (r/(2*‖Complex.exp (G p)‖)*(r/R)^n) *
        ‖Complex.exp (G w)/(1+Complex.exp (w-s))‖ ≤ (π/r)*B := by
  have hU : 0 < ‖Complex.exp (G p)‖ := by rw [Complex.norm_exp]; positivity
  have hS : 0 < π/r := div_pos pi_pos hr
  have h1 :=
    intermediate_logistic_trace_bound_of_re hδ hδ1 G w p hG gap
  calc
    _ ≤ (r/(2*‖Complex.exp (G p)‖)*(r/R)^n) *
      ((2/δ)*exp M*‖Complex.exp (G p)‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (r/δ)*exp M*(r/R)^n := by field_simp
    _ = (π/r)*((r/((π/r)*δ))*exp M*(r/R)^n) := by field_simp
    _ ≤ (π/r)*B := mul_le_mul_of_nonneg_left hbudget hS.le

theorem intermediate_scaled_logistic_trace_of_budget {n : ℕ} {s r R δ M B : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hbudget : (r/((π/r)*δ))*exp M*(r/R)^n ≤ B)
    (G : ℂ → ℂ) (w p : ℂ) (hG : ‖G w-G p‖ ≤ M)
    (gap : ∀ l : ℤ, δ ≤ ‖w-(⟨s,(2*(l:ℝ)+1)*π⟩:ℂ)‖) :
    (r/(2*‖Complex.exp (G p)‖)*(r/R)^n) *
        ‖Complex.exp (G w)/(1+Complex.exp (w-s))‖ ≤ (π/r)*B :=
  intermediate_scaled_logistic_trace_of_re_budget hr hR hδ hδ1 hbudget G w p
    ((Complex.re_le_norm _).trans hG) gap

theorem intermediate_scaled_logistic_trace {n : ℕ} {s r R δ M B : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hbudget : (2*r/((π/r)*δ))*exp M*(r/R)^n ≤ B)
    (G : ℂ → ℂ) (w p : ℂ) (hG : ‖G w-G p‖ ≤ M)
    (gap : ∀ l : ℤ, δ ≤ ‖w-(⟨s,(2*(l:ℝ)+1)*π⟩:ℂ)‖) :
    (r/(2*‖Complex.exp (G p)‖)*(r/R)^n) *
        ‖Complex.exp (G w)/(1+Complex.exp (w-s))‖ ≤ (π/r)*B := by
  apply intermediate_scaled_logistic_trace_of_budget hr hR hδ hδ1 _ G w p hG gap
  apply le_trans _ hbudget
  have hc : r/((π/r)*δ) ≤ 2*r/((π/r)*δ) :=
    div_le_div_of_nonneg_right (by linarith only [hr]) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (exp_pos _).le) (by positivity)

/-- The written rational cutoff for the circle budget is stronger than the
hundredth required by the adjacent Fourier boundary pair. -/
theorem intermediate_exp_neg_five_lt : Real.exp (-5) < (1/100:ℝ) := by
  have ht := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5) 7
  have h5 : (100:ℝ) < exp 5 := by
    norm_num [Finset.sum_range_succ] at ht
    linarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) h5

#print axioms intermediate_scaled_logistic_trace_of_re_budget
#print axioms intermediate_scaled_logistic_trace_of_budget
#print axioms intermediate_scaled_logistic_trace
#print axioms intermediate_exp_neg_five_lt
end OpenMathResearch.LongCycleExcedances
