import PlantBase

/-! Global and local extrema of the two steady plant costs. -/
namespace Economic
noncomputable section

private theorem z_bound (x : ℝ) : -(1/4) ≤ z x := by
  unfold z
  linarith [sq_nonneg (x - 1/2)]

private theorem flat_factor (a : ℝ) (ha : 1 ≤ a) (u : ℝ) (hu : -(1/4) ≤ u) :
    0 < a * (2*u^3 + 3*u^2 + 4*u + 4) - (u^2 + 4*u + 12)/48 := by
  have h := mul_nonneg (sq_nonneg u) (show 0 ≤ 2*u + 2 by linarith)
  have h' : 0 ≤ 2*u^3 + 3*u^2 + 4*u + 4 := by linarith [sq_nonneg u]
  linarith [sq_nonneg u, mul_nonneg (sub_nonneg.mpr ha) h']

theorem peak_lower (a : ℝ) (ha : 1 ≤ a) (x : ℝ) (hx : x ≠ 2) :
    value (peak a) 2 < value (peak a) x := by
  apply lt_of_sub_pos
  have h : 0 < a * (z x + 1) - 1/6 := by
    have hz := z_bound x
    linarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ z x + 1 by linarith)]
  rw [show value (peak a) x - value (peak a) 2 =
      (x-2)^2 * ((x+1)^2 * (a * (z x + 1) - 1/6) + 1/3) by
    unfold value cost peak z
    ring]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
    (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) h.le) (by norm_num))

theorem flat_lower (a : ℝ) (ha : 1 ≤ a) (x : ℝ) (hx : x ≠ 2) :
    value (flat a) 2 < value (flat a) x := by
  apply lt_of_sub_pos
  have h := flat_factor a ha (z x) (z_bound x)
  rw [show value (flat a) x - value (flat a) 2 =
      (x-2)^2 * ((x+1)^2 * (a * (2*z x^3 + 3*z x^2 + 4*z x + 4) -
        (z x^2 + 4*z x + 12)/48) + 1/3) by
    unfold value cost flat z
    ring]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
    (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) h.le) (by norm_num))

theorem peak_local (a : ℝ) (ha : 1 ≤ a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, x ≠ 1 → |x-1| < δ → value (peak a) x < value (peak a) 1 := by
  let q (x : ℝ) := 1 + x^2 * (a * (z x - 3) - 1/6)
  have hc : ContinuousAt q 1 := by unfold q z; fun_prop
  have h : q 1 < 0 := by unfold q z; linarith
  obtain ⟨δ, hd, hdq⟩ := Metric.eventually_nhds_iff.mp (hc.eventually_lt continuousAt_const h)
  refine ⟨δ, hd, fun x hx hxδ => ?_⟩
  have hq : q x < 0 := hdq (by rwa [Real.dist_eq])
  apply sub_neg.mp
  rw [show value (peak a) x - value (peak a) 1 = (x-1)^2 * q x by
    unfold value cost peak q z
    ring]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) hq

theorem flat_local (a : ℝ) (_ha : 1 ≤ a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, x ≠ 1 → |x-1| < δ → value (flat a) 1 < value (flat a) x := by
  let q (x : ℝ) := 1 + x^2 * z x^2 * (a * (2*z x - 5) - 1/48)
  have hc : ContinuousAt q 1 := by unfold q z; fun_prop
  have h : 0 < q 1 := by unfold q z; norm_num
  obtain ⟨δ, hd, hdq⟩ := Metric.eventually_nhds_iff.mp (continuousAt_const.eventually_lt hc h)
  refine ⟨δ, hd, fun x hx hxδ => ?_⟩
  have hq : 0 < q x := hdq (by rwa [Real.dist_eq])
  apply lt_of_sub_pos
  rw [show value (flat a) x - value (flat a) 1 = (x-1)^2 * q x by
    unfold value cost flat q z
    ring]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) hq

end
end Economic
