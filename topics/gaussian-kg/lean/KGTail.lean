import KGCall
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Explicit bounds for the positive part of a shifted standard Gaussian.
The shift in the final estimate increases the density by at least 10000
throughout the region where the positive part is nonzero. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Bonus

private lemma shifted_formula (x : ℝ) :
    U 1 x = ∫ r : ℝ, gaussianPDFReal x 1 r * max r 0 := by
  calc
    U 1 x = ∫ r : ℝ, max r 0 ∂((gaussianReal 0 1).map (x + ·)) := by
      unfold U
      rw [integral_map (by fun_prop) (by fun_prop)]
    _ = ∫ r : ℝ, gaussianPDFReal x 1 r * max r 0 := by
      rw [gaussianReal_map_const_add, zero_add,
        integral_gaussianReal_eq_integral_smul (by simp)]
      simp only [smul_eq_mul]

private lemma shifted_integrable (x : ℝ) :
    Integrable (fun r : ℝ => gaussianPDFReal x 1 r * max r 0) volume := by
  have hi : Integrable id (gaussianReal x 1) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hp : Integrable (fun r : ℝ => max r 0) (gaussianReal x 1) := hi.pos_part
  rw [gaussianReal_of_var_ne_zero _ (by simp),
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hp
  simpa only [toReal_gaussianPDF, smul_eq_mul] using hp

theorem u64_pos : 0 < U 1 (-64) := by
  rw [shifted_formula]
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 1) ?_ (shifted_integrable _) ?_ ?_
  · unfold gaussianPDFReal
    fun_prop
  · exact fun r => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (le_max_right _ _)
  · exact (mul_pos (gaussianPDFReal_pos _ _ _ (by simp))
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).ne'

/-- The pointwise quadratic majorant uses only the second moment. -/
theorem u64_le : U 1 (-64) ≤ 1 / 4 := by
  have moment : (∫ r : ℝ, r ^ 2 ∂gaussianReal 0 1) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using h
  have hs : Integrable (fun r : ℝ => r ^ 2) (gaussianReal 0 1) :=
    Integrable.of_integral_ne_zero (by rw [moment]; norm_num)
  calc
    U 1 (-64) ≤ ∫ r : ℝ, r ^ 2 / 256 ∂gaussianReal 0 1 := by
      unfold U
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => le_max_right _ _) (hs.div_const _) ?_
      apply ae_of_all
      intro r
      change max (-64 + r) 0 ≤ r ^ 2 / 256
      exact max_le (by nlinarith [sq_nonneg (r - 128)]) (by positivity)
    _ ≤ 1 / 4 := by rw [integral_div, moment]; norm_num

private lemma large_exp : (10000 : ℝ) ≤ Real.exp 12 := by
  calc
    (10000 : ℝ) ≤ (5 / 2 : ℝ) ^ 12 := by norm_num
    _ ≤ Real.exp 1 ^ 12 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    _ = Real.exp 12 := by simpa using (Real.exp_natCast_mul 12 1).symm

private lemma density_shift (r : ℝ) (hr : 0 ≤ r) :
    10000 * gaussianPDFReal (-64) 1 r ≤ gaussianPDFReal (-(997 / 1000 * 64)) 1 r := by
  unfold gaussianPDFReal
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_right large_exp (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, NNReal.coe_one]
  nlinarith

theorem u64_shift : 10000 * U 1 (-64) ≤ U 1 (-(997 / 1000 * 64)) := by
  rw [shifted_formula, shifted_formula, ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (shifted_integrable _) ?_
  · exact ae_of_all _ fun r =>
      mul_nonneg (by norm_num) (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (le_max_right _ _))
  · apply ae_of_all
    intro r
    change 10000 * (gaussianPDFReal (-64) 1 r * max r 0) ≤
      gaussianPDFReal (-(997 / 1000 * 64)) 1 r * max r 0
    rcases le_total r 0 with hr | hr
    · simp [max_eq_right hr]
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (density_shift r hr) (le_max_right _ _)

end Bonus
