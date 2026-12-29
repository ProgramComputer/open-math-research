import BasicTilt

noncomputable section
namespace Tilt
open Real Set

private theorem lower_product {u : ℝ} (hu : 0 < u) :
    0 < sinh u * cosh u - u - 2 / 3 * u^3 := by
  refine HyperAux.rise (f := fun t => sinh t * cosh t - t - 2 / 3 * t^3)
    (f' := fun t => 2 * (sinh t ^ 2 - t^2)) ?_ (by simp) ?_ hu
  · intro t
    refine ((((hasDerivAt_sinh t).mul (hasDerivAt_cosh t)).sub
      (hasDerivAt_id' t)).sub (((hasDerivAt_id' t).pow 3).const_mul (2/3))).congr_deriv ?_
    nlinarith [cosh_sq_sub_sinh_sq t]
  · intro t ht
    exact mul_pos two_pos (sub_pos.mpr (pow_lt_pow_left₀
      (self_lt_sinh_iff.mpr ht) ht.le (by decide)))

private theorem lower_four {u : ℝ} (hu : 0 < u) :
    0 < sinh u ^ 2 - u ^ 2 - u^4 / 3 := by
  refine HyperAux.rise (f := fun t => sinh t ^ 2 - t ^ 2 - t^4 / 3)
    (f' := fun t => 2 * (sinh t * cosh t - t - 2 / 3 * t^3)) ?_ (by simp) ?_ hu
  · intro t
    refine ((((hasDerivAt_sinh t).pow 2).sub
      ((hasDerivAt_id' t).pow 2)).sub (((hasDerivAt_id' t).pow 4).div_const 3)).congr_deriv ?_
    ring
  · exact fun t ht => mul_pos two_pos (lower_product ht)

theorem Q_bound {u : ℝ} (hu : 0 < u) : Q u * (3 + u^2) < 3 := by
  rw [Q_eq hu, div_pow, div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos (sinh_pos_iff.mpr hu))]
  linarith [lower_four hu]

/-- No expansion at the origin is needed. -/
theorem cap_strict {u : ℝ} (hu : 0 < u) : 3 * (1 - Q u) < u^2 := by
  have h := X_add_Q hu
  have hq : Q u = X u ^ 2 - u ^ 2 := rfl
  nlinarith [sq_nonneg (X u - 1)]

def line (m u : ℝ) := sqrt (1 - Q u) * (X u / u - m)

theorem cap_zero {u d : ℝ} (hu : 0 < u) (hd : 3 * d^2 ≤ 1) :
    d ≤ line 0 u := by
  have hv := sub_pos.mpr (Q_lt_one hu)
  have hx := X_gt_one hu
  have hq : Q u = X u ^ 2 - u ^ 2 := rfl
  have h1 : 3 + u^2 ≤ 3 * X u^2 := by linarith [cap_strict hu, sq_nonneg u]
  have h2 : u^2 ≤ (1 - Q u) * (3 * X u^2) :=
    le_trans (by linarith [Q_bound hu] : u^2 ≤ (1 - Q u) * (3 + u^2))
      (mul_le_mul_of_nonneg_left h1 hv.le)
  rw [line, sub_zero, ← mul_div_assoc, le_div_iff₀ hu]
  have h3 := mul_le_mul_of_nonneg_right hd (sq_nonneg u)
  have h4 : (d * u)^2 ≤ (sqrt (1 - Q u) * X u)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hv.le]
    linarith
  exact le_of_sq_le_sq h4 (mul_nonneg (sqrt_nonneg _) (zero_le_one.trans hx.le))

end Tilt
end
