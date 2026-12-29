import Hyper

noncomputable section
namespace Tilt
open Real Set

namespace HyperAux

/-- The slope of 1-Q with respect to X. -/
def slope (u : ℝ) : ℝ := 2 * (X u - 1) * Q u / (X u - Q u)

theorem slope_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt slope
      (2 * Q u * ((1 - Q u) * (X u - Q u) - 2 * (X u - 1)^2 * X u) /
        (u * (X u - Q u)^2)) u := by
  have hgap : 0 < X u - Q u := sub_pos.mpr ((Q_lt_one hu).trans (X_gt_one hu))
  have hx := derivX hu
  have hq := derivQ hu
  refine ((((hx.sub (hasDerivAt_const u (1 : ℝ))).const_mul 2).mul hq).div
    (hx.sub hq) hgap.ne').congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  have he : L u = (X u - 1) / u := by
    rw [X]
    field_simp
    ring
  rw [he]
  field_simp
  ring

theorem slope_neg {u : ℝ} (hu : 0 < u) : deriv slope u < 0 := by
  have hv := sub_pos.mpr (Q_lt_one hu)
  have hb := sub_pos.mpr (X_gt_one hu)
  have hgap : 0 < X u - Q u := by linarith
  have hsmall : 1 - Q u < X u - 1 := by linarith [X_add_Q hu]
  have h : (1 - Q u) * (X u - Q u) < 2 * (X u - 1)^2 * X u := by
    calc
      _ < (X u - 1) * (X u - Q u) := mul_lt_mul_of_pos_right hsmall hgap
      _ < (X u - 1) * (2 * (X u - 1)) := mul_lt_mul_of_pos_left (by linarith) hb
      _ = 2 * (X u - 1)^2 * 1 := by ring
      _ < _ := mul_lt_mul_of_pos_left (X_gt_one hu) (by positivity)
  rw [(slope_deriv hu).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (Q_pos hu)) (sub_neg.mpr h))
    (by positivity)

theorem slope_anti : StrictAntiOn slope (Ioi (0 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) ?_ ?_
  · intro u hu
    exact (slope_deriv hu).continuousAt.continuousWithinAt
  · intro u hu
    exact slope_neg (interior_subset hu : u ∈ Ioi (0 : ℝ))

/-- The Cauchy mean value theorem locates this secant slope at an earlier point. -/
theorem slope_lt_secant {u : ℝ} (hu : 0 < u) :
    slope u < (1 - Q u) / (X u - 1) := by
  have hx : Continuous X := continuous_const.add (continuous_id.mul L_cont)
  have hq : Continuous Q := (hx.pow 2).sub (continuous_id.pow 2)
  obtain ⟨v, hv, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    Q (fun t => -2 * L t * Q t) hu hq.continuousOn (fun _ ht => derivQ ht.1)
    X (fun t => (X t - Q t) / t) hx.continuousOn (fun _ ht => derivX ht.1)
  rw [X_zero, Q_zero] at he
  have hvp : 0 < v := hv.1
  have hgap : 0 < X v - Q v := sub_pos.mpr ((Q_lt_one hvp).trans (X_gt_one hvp))
  have hu1 := sub_pos.mpr (X_gt_one hu)
  apply lt_of_lt_of_eq (slope_anti hvp hu hv.2)
  rw [slope, div_eq_div_iff hgap.ne' hu1.ne']
  have hel : L v = (X v - 1) / v := by
    rw [X]
    field_simp
    ring
  rw [hel] at he
  field_simp at he
  linarith only [he]

end HyperAux

/-- The secant slopes of 1-Q from X = 1 are strictly decreasing. -/
theorem ratio_anti :
    StrictAntiOn (fun u => (1 - Q u) / (X u - 1)) (Ioi (0 : ℝ)) := by
  have hd := fun (u : ℝ) (hu : 0 < u) =>
    ((hasDerivAt_const u (1 : ℝ)).sub (derivQ hu)).fun_div
      ((derivX hu).sub (hasDerivAt_const u (1 : ℝ))) (sub_pos.mpr (X_gt_one hu)).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) ?_ ?_
  · intro u hu
    exact (hd u hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [isOpen_Ioi.interior_eq, mem_Ioi] at hu
    have hu1 := sub_pos.mpr (X_gt_one hu)
    have hgap : 0 < X u - Q u := sub_pos.mpr ((Q_lt_one hu).trans (X_gt_one hu))
    have h := HyperAux.slope_lt_secant hu
    rw [HyperAux.slope, div_lt_div_iff₀ hgap hu1] at h
    have hdv := (hd u hu).deriv
    simp only [Pi.sub_apply, sub_zero, zero_sub] at hdv
    rw [hdv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hu1)
    have hel : L u = (X u - 1) / u := by
      rw [X]
      field_simp
      ring
    rw [hel]
    field_simp
    linarith only [h]

end Tilt
end
