import AdmmData

/-!
# Bounds for partial sums in the ADMM estimate

A single weighted Cauchy inequality controls both ordinary sums and sums of
increments with growing coefficients.
-/

open scoped InnerProductSpace
namespace Admm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma mean_step {k : ℝ} (hk : 1 ≤ k) (E X : H) :
    1 / (k + 1) * ‖E + X‖ ^ 2 ≤ 1 / k * ‖E‖ ^ 2 + ‖X‖ ^ 2 := by
  have hk0 : 0 < k := by linarith
  have hs := sq_nonneg ‖E - k • X‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hs
  rw [norm_add_sq_real]
  field_simp
  linarith only [hs]

lemma spread_step {k M : ℝ} {P : H} (hk : 2 ≤ k) (δ : H)
    (hm : 2 * ‖P‖ ^ 2 ≤ max 1 (k - 2) * M) (hcase : k = 2 ∨ 3 ≤ k) :
    2 * ‖P - (k - 2) • δ‖ ^ 2 ≤
      max 1 (k + 1 - 2) * (M + (2 * k ^ 2 - 3 * k - 1) * ‖δ‖ ^ 2) := by
  rw [max_eq_right (by linarith : 1 ≤ k + 1 - 2)]
  rcases hcase with rfl | hk3
  · norm_num at hm ⊢
    exact le_trans hm (le_add_of_nonneg_right (sq_nonneg _))
  have hk1 : 1 ≤ k - 2 := by linarith
  have hk0 : 0 < k - 2 := by linarith
  rw [max_eq_right hk1] at hm
  have hs := mean_step hk1 P (-((k - 2) • δ))
  rw [← sub_eq_add_neg, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hs
  have hm' : 2 * (1 / (k - 2) * ‖P‖ ^ 2) ≤ M := by
    field_simp
    linarith only [hm]
  have hd : 2 * (k - 2) ^ 2 ≤ 2 * k ^ 2 - 3 * k - 1 := by linarith
  have hb : 2 * (1 / (k - 2 + 1) * ‖P - (k - 2) • δ‖ ^ 2) ≤
      M + (2 * k ^ 2 - 3 * k - 1) * ‖δ‖ ^ 2 := by
    linarith only [hs, hm', mul_le_mul_of_nonneg_right hd (sq_nonneg ‖δ‖)]
  have hpos : 0 < k - 2 + 1 := by linarith
  field_simp at hb
  linarith only [hb]

end Admm
