import AdmmData

/-! A change of scale in the initial energy, by completion of two squares. -/

open scoped InnerProductSpace
namespace Admm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {n a b : ℝ}

private lemma fraction_bounds (ha : 1 ≤ a) (hb : 0 < b) :
    0 < b / (a + b) ∧ b / (a + b) < 1 := by
  have hab : 0 < a + b := by linarith
  exact ⟨div_pos hb hab, (div_lt_one hab).2 (by linarith)⟩

/-- The weight on the lagged second block lies between zero and one third. -/
theorem scale_bounds (hn : 4 ≤ n) (ha : 1 ≤ a) (hb : 0 < b) :
    let s := b / (a + b)
    let h := s / (n - s)
    0 ≤ h ∧ h ≤ 1/3 := by
  obtain ⟨hs, hs'⟩ := fraction_bounds ha hb
  have hd : 0 < n - b / (a + b) := by linarith only [hn, hs']
  exact ⟨(div_pos hs hd).le, (div_le_iff₀ hd).2 (by linarith only [hn, hs'])⟩

private lemma two_squares {r h K : ℝ} (hr : 0 ≤ r) (hk : (1 + r) * K = r)
    (hh : (1 + r) * (1 + h) = 1 + (a + 1) * h) (u z U T : H) :
    K * (‖u + T‖^2 + ‖z‖^2) ≤ ‖u‖^2 + ‖z + U‖^2 + r * ‖T‖^2 +
      2 * h * ⟪U, z⟫_ℝ + ((a + 2) * h + (a + 1) * h^2) * ‖U‖^2 := by
  have hc : (a + 2) * h + (a + 1) * h^2 = (1 + r) * (1 + h)^2 - 1 := by
    rw [sq (1 + h), ← mul_assoc (1 + r), hh]
    ring
  have hu := sq_nonneg ‖u - r • T‖
  have hz := sq_nonneg ‖z + ((1 + r) * (1 + h)) • U‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hu
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hz
  apply le_of_mul_le_mul_left _ (show 0 < 1 + r by linarith)
  rw [← mul_assoc, hk, hc, norm_add_sq_real, norm_add_sq_real, real_inner_comm z U]
  linarith only [hu, hz]

/-- The harmonic curvature correction recovered from the initial energy. -/
theorem scale (hn : 4 ≤ n) (ha : 1 ≤ a) (hb : 0 < b) (u z U T : H) :
    let s := b / (a + b)
    let C := a * s
    let h := s / (n - s)
    let K := C / (n + C)
    K * (‖u + T‖^2 + ‖z‖^2) ≤ ‖u‖^2 + ‖z + U‖^2 + C / n * ‖T‖^2 +
      2 * h * ⟪U, z⟫_ℝ + ((a + 2) * h + (a + 1) * h^2) * ‖U‖^2 := by
  intro s C h K
  have hn' : 0 < n := by linarith
  obtain ⟨hs, hs'⟩ := fraction_bounds ha hb
  have hC : 0 < C := mul_pos (by linarith : 0 < a) hs
  have hd : 0 < n - s := sub_pos.mpr (lt_of_lt_of_le hs' (by linarith))
  have hk : (1 + C / n) * K = C / n := by
    apply (eq_div_iff hn'.ne').2
    rw [mul_right_comm, add_mul, one_mul, div_mul_cancel₀ _ hn'.ne']
    exact mul_div_cancel₀ _ (add_pos hn' hC).ne'
  have he : h * n = s * (1 + h) := by
    have eq : h * (n - s) = s := div_mul_cancel₀ _ hd.ne'
    linarith only [eq]
  have hh : C / n * (1 + h) = a * h := by
    apply mul_right_cancel₀ hn'.ne'
    rw [mul_right_comm (C / n), div_mul_cancel₀ _ hn'.ne', mul_assoc a h, he]
    exact mul_assoc a s (1 + h)
  apply two_squares (div_pos hC hn').le hk _ u z U T
  linarith only [hh]

end Admm
