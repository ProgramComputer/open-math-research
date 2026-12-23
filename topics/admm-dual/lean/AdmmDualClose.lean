import AdmmData

/-! A stronger estimate on the lag of the second block.
Adapted from AdmmClose in the primal residual proof. Reserving twice
the usual weight on the last lag pays for evaluating the dual function. -/

namespace Admm

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma scaled_norm (k : ℝ) (v : H) : ‖k • v‖ ^ 2 = k^2 * ‖v‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Weighted Cauchy applied to the accumulated deviation and final mismatch. -/
private lemma shifted_bound {n k M : ℝ} {P : H} (U : H) (hn : 4 ≤ n)
    (hk : n - 2 + k^2 ≤ 2*n) (hM : 2 * ‖P‖^2 ≤ (n - 2) * M) :
    ‖P + k • U‖^2/n ≤ M + 2 * ‖U‖^2 := by
  have hn' : 0 < n := by linarith
  have hr : 0 < n - 2 := by linarith
  apply (div_le_iff₀ hn').2
  apply le_of_mul_le_mul_left _ hr
  calc
    (n - 2) * ‖P + k • U‖^2 ≤
        (n - 2 + k^2) * (‖P‖^2 + (n - 2) * ‖U‖^2) := by
      have hsq := sq_nonneg ‖k • P - (n - 2) • U‖
      rw [norm_sub_sq_real, scaled_norm, scaled_norm, real_inner_smul_left,
        real_inner_smul_right] at hsq
      rw [norm_add_sq_real, scaled_norm, real_inner_smul_right]
      linarith only [hsq]
    _ ≤ 2*n * (‖P‖^2 + (n - 2) * ‖U‖^2) :=
      mul_le_mul_of_nonneg_right hk
        (add_nonneg (sq_nonneg _) (mul_nonneg hr.le (sq_nonneg _)))
    _ ≤ (n - 2) * ((M + 2 * ‖U‖^2) * n) := by
      linarith only [mul_le_mul_of_nonneg_left hM hn'.le]

private lemma shift_identity {n : ℝ} (h : ℝ) (E X U : H) (hn : 0 < n) :
    ‖E - n • X - U + (2+h) • U‖^2 / n =
      1/n * ‖E‖^2 + n * ‖X‖^2 + (1+h)^2/n * ‖U‖^2
        - 2 * ⟪X, E⟫_ℝ - 2*(1+h) * ⟪X, U⟫_ℝ + 2*(1+h)/n * ⟪U, E⟫_ℝ := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_right, real_inner_comm]
  field_simp
  ring

/-- Closing estimate after using the bound on the accumulated deviations. -/
theorem dual_close {n a h M : ℝ} {E X U : H} (d : H) (hn : 4 ≤ n) (ha : 1 ≤ a)
    (hh : 0 ≤ h) (hh' : h ≤ 1/3) (hM : 2 * ‖E - n • X - U‖ ^ 2 ≤ (n - 2) * M) :
    0 ≤ 2 * ‖X + U‖ ^ 2 + 2 * ⟪X, E - (X + U)⟫_ℝ + M
      + (a - 1) * (1/n * ‖E‖ ^ 2 + n * ‖X‖ ^ 2 + ‖U‖ ^ 2)
      - (a/n * ‖E‖ ^ 2 + 2*(1+h)/n * ⟪U, E⟫_ℝ
          + (1+h)^2/n * ‖U‖ ^ 2 + n*a * ‖X‖ ^ 2)
      + 2*h * ⟪U, a • U + (X + U) + d⟫_ℝ
      - ((a+2)*h + (a+1)*h^2) * ‖U‖ ^ 2 + ((n-1)^2-2*n) * ‖d‖ ^ 2 := by
  have hn' : 0 < n := by linarith
  have hk : n - 2 + (2+h)^2 ≤ 2*n := by
    nlinarith [mul_nonneg hh (sub_nonneg.mpr hh')]
  have hshift := shifted_bound U hn hk hM
  rw [shift_identity h E X U hn'] at hshift
  have hud := sq_nonneg ‖h • U + d‖
  rw [norm_add_sq_real, scaled_norm, real_inner_smul_left] at hud
  have hcoef : 2 + h^2 ≤ a+1+a*h-(a+1)*h^2 := by
    have hsmall : 0 ≤ h - 3*h^2 := by
      linarith only [mul_nonneg hh (sub_nonneg.mpr hh')]
    have hpos : 0 ≤ 1 + h - h^2 := by linarith [sq_nonneg h]
    linarith only [hsmall, mul_nonneg (sub_nonneg.mpr ha) hpos]
  have hd : 1 ≤ (n-1)^2-2*n := by nlinarith [sq_nonneg (n-4)]
  rw [norm_add_sq_real, inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq,
    inner_add_right, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm X U]
  rw [show a / n = a * (1/n) by ring]
  linarith only [hshift, hud, mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖U‖),
    mul_le_mul_of_nonneg_right hd (sq_nonneg ‖d‖)]

end Admm
