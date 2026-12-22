import AdmmData

/-!
# The two curvature terms in the ADMM residual estimate

The average and the final iterate use the same quadratic inequality.
The curvature left after subtracting the harmonic term controls the
difference between the first block and its share of the residual.
-/

open scoped InnerProductSpace
namespace Admm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma tail_square {a b s C : ℝ} (ha : 1 ≤ a) (hb : 0 < b)
    (hs : s = b / (a + b)) (hC : C = a * s) (X Z W : H) :
    C * ‖X + Z‖ ^ 2 + 2 * s * ⟪W, X + Z⟫_ℝ ≤
      a * ‖X‖ ^ 2 + b * ‖Z‖ ^ 2 + 2 * ⟪W, X⟫_ℝ + ‖W‖ ^ 2 := by
  have hab : 0 < a + b := by linarith
  let V := X - s • (X + Z)
  have hid : a * ‖X‖ ^ 2 + b * ‖Z‖ ^ 2 =
      C * ‖X + Z‖ ^ 2 + (a + b) * ‖V‖ ^ 2 := by
    dsimp [V]
    rw [hC, hs]
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm X Z]
    field_simp
    ring
  have hv : 0 ≤ ‖W + V‖ ^ 2 + (a + b - 1) * ‖V‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  have hinner : ⟪W, V⟫_ℝ = ⟪W, X⟫_ℝ - s * ⟪W, X + Z⟫_ℝ := by
    rw [show V = X - s • (X + Z) from rfl, inner_sub_right, real_inner_smul_right]
  rw [norm_add_sq_real, hinner] at hv
  linarith only [hid, hv]

/-- Simultaneous estimate for the means and the terminal pair. -/
lemma tail_bound {n a b s C h : ℝ} (hn : 4 ≤ n) (ha : 1 ≤ a) (hb : 0 < b)
    (hs : s = b / (a + b)) (hC : C = a * s) (hh : h = s / (n - s))
    (X Z d E J U : H) :
    C / n * ‖E + J‖ ^ 2 + 2 * h * ⟪U, E + J⟫_ℝ +
      n * C * ‖X + Z‖ ^ 2 + 2 * n * ⟪d, X⟫_ℝ ≤
    b / n * ‖J‖ ^ 2 + n * b * ‖Z‖ ^ 2 + 2 * n * s * ⟪d, X + Z⟫_ℝ +
      a / n * ‖E‖ ^ 2 + 2 * (1 + h) / n * ⟪U, E⟫_ℝ +
      (1 + h) ^ 2 / n * ‖U‖ ^ 2 + n * a * ‖X‖ ^ 2 + n * ‖d‖ ^ 2 := by
  have hn' : 0 < n := by linarith
  have hs' : s < 1 := by
    rw [hs, div_lt_iff₀ (by linarith : 0 < a + b)]
    linarith
  have hnh : n * h = s * (1 + h) := by
    have he := (eq_div_iff (by linarith : n - s ≠ 0)).mp hh
    linarith only [he]
  have mean := tail_square ha hb hs hC E J ((1 + h) • U)
  have hnorm : ‖(1 + h) • U‖ ^ 2 = (1 + h) ^ 2 * ‖U‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_inner_smul_left, real_inner_smul_left, hnorm] at mean
  have endpoint := tail_square ha hb hs hC X Z (-d)
  rw [inner_neg_left, inner_neg_left] at endpoint
  have m : C / n * ‖E + J‖ ^ 2 + 2 * h * ⟪U, E + J⟫_ℝ ≤
      b / n * ‖J‖ ^ 2 + a / n * ‖E‖ ^ 2 + 2 * (1 + h) / n * ⟪U, E⟫_ℝ +
      (1 + h) ^ 2 / n * ‖U‖ ^ 2 := by
    field_simp
    linarith only [mean, congrArg (fun w : ℝ => w * ⟪U, E + J⟫_ℝ) hnh]
  rw [norm_neg] at endpoint
  linarith only [m, mul_le_mul_of_nonneg_left endpoint hn'.le]

end Admm
