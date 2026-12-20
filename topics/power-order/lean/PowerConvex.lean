import PowerSlope
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The power inequalities used for exponents at least one. -/

namespace PowerOrder

private lemma S_mono {p r s : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) :
    S p r ≤ S p s := by
  have h := (convexOn_rpow hp).secant_mono (a := 1) (Set.mem_Ici.mpr zero_le_one)
    (Set.mem_Ici.mpr hr) (Set.mem_Ici.mpr (hr.trans hrs)) (hrs.trans_lt hs).ne hs.ne hrs
  unfold S
  rw [← neg_div_neg_eq, ← neg_div_neg_eq (1 - s ^ p) (1 - s)]
  simpa only [neg_sub, Real.one_rpow] using h

/-- Increasing the start time makes the ratio of the longer power increment
to the shorter one decrease weakly. -/
theorem ratio_mono_convex {p a b x y : ℝ} (hp : 1 ≤ p) (hb : 0 < b) (hab : b < a)
    (hx : 0 < x) (hxy : x ≤ y) :
    delta p y a / delta p y b ≤ delta p x a / delta p x b := by
  have hp' := zero_lt_one.trans_le hp
  have ha := hb.trans hab
  let f := fun t => delta p t a / delta p t b
  have hd : DifferentiableOn ℝ f (Set.Ioi 0) := fun t ht =>
    ((delta_deriv hp' ht ha).div (delta_deriv hp' ht hb)
      (delta_pos hp' (Set.mem_Ioi.mp ht).le hb).ne').differentiableAt.differentiableWithinAt
  suffices h : AntitoneOn f (Set.Ioi 0) from h hx (hx.trans_le hxy) hxy
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _) hd.continuousOn (hd.mono interior_subset)
  intro t ht
  have ht' : 0 < t := interior_subset ht
  have da := delta_pos hp' ht'.le ha
  have db := delta_pos hp' ht'.le hb
  have hr : t / (t + a) ≤ t / (t + b) :=
    div_le_div_of_nonneg_left ht'.le (by positivity) (by linarith)
  have hs : t / (t + b) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hr' : 0 ≤ t / (t + a) := by positivity
  have hS := div_le_div_of_nonneg_left zero_le_one (S_pos hp' hr' (hr.trans_lt hs))
    (S_mono hp hr' hr hs)
  have hder := (delta_deriv hp' ht' ha).div (delta_deriv hp' ht' hb) db.ne'
  change deriv ((fun z => delta p z a) / (fun z => delta p z b)) t ≤ 0
  rw [hder.deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  apply sub_nonpos.mpr
  rw [mul_comm (delta p t a), mul_right_comm _ (delta p t a)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hS 1) (by positivity)) db.le) da.le

/-- Transfer a difference of completion costs from the shorter to the longer
job. The two secants change in opposite directions after rescaling. -/
theorem transfer_convex {p a b x y : ℝ} (hp : 1 ≤ p) (hb : 0 < b) (hab : b < a)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    delta p y a / delta p y b * ((y+b)^p - (x+b)^p) ≤
      a/b * ((y+a)^p - (x+a)^p) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  have hy := hx.trans_lt hxy
  have hp' := zero_lt_one.trans_le hp
  have ha := hb.trans hab
  have hxa : 0 ≤ x + a := by positivity
  have hxb : 0 ≤ x + b := by positivity
  have hya : 0 < y + a := by positivity
  have hyb : 0 < y + b := by positivity
  have hr : (x + b) / (y + b) ≤ (x + a) / (y + a) := by
    rw [div_le_div_iff₀ hyb hya]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr hab.le)]
  have hs : y / (y + a) ≤ y / (y + b) :=
    div_le_div_of_nonneg_left hy.le hyb (by linarith)
  have hr' : (x + a) / (y + a) < 1 :=
    (div_lt_one hya).mpr (add_lt_add_left hxy a)
  have hs' : y / (y + b) < 1 := (div_lt_one hyb).mpr (by linarith)
  have h := mul_le_mul (S_mono hp (by positivity) hr hr') (S_mono hp (by positivity) hs hs')
    (S_pos hp' (by positivity) (hs.trans_lt hs')).le (S_pos hp' (by positivity) hr').le
  rw [S_scale hxb (by linarith : x + b < y + b), S_scale hy.le (lt_add_of_pos_right y ha),
    S_scale hxa (by linarith : x + a < y + a), S_scale hy.le (lt_add_of_pos_right y hb),
    add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, add_sub_cancel_left,
    add_sub_cancel_left] at h
  have hdiff := sub_pos.mpr hxy
  have db : 0 < (y + b) ^ p - y ^ p := delta_pos hp' hy.le hb
  unfold delta
  field_simp at h ⊢
  linarith only [h]

/-- A strict local comparison valid at arbitrarily large times gives the weak
Smith-ratio bound. Rescale by the reciprocal of the time, so that the two
sides coincide at zero and their right derivatives can be compared. -/
theorem ratio_limit {p a b u v : ℝ} (hp : 1 ≤ p) (hb : 0 < b) (hab : b < a)
    (hl : ∀ t : ℝ, 0 ≤ t → v * ((t+a+b)^p - (t+b)^p) < u * ((t+a+b)^p - (t+a)^p)) :
    a/b * v ≤ u := by
  have hd (c : ℝ) : HasDerivAt (fun h : ℝ => (1 + h * c) ^ p) (c * p) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const c).const_add 1).rpow_const (Or.inr hp)
  have hL := ((hd (a+b)).sub (hd b)).const_mul v
  have hR := ((hd (a+b)).sub (hd a)).const_mul u
  have hle : v * ((a+b) * p - b * p) ≤ u * ((a+b) * p - a * p) := by
    apply le_of_tendsto_of_tendsto hL.tendsto_slope_zero_right hR.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    simp only [Pi.sub_apply, zero_add, zero_mul, sub_self, mul_zero, sub_zero,
      smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh'.le)
    have scale (c : ℝ) (hc : 0 < c) : (1 + h * c) ^ p = h ^ p * (h⁻¹ + c) ^ p := by
      rw [← Real.mul_rpow hh'.le (by positivity), mul_add, mul_inv_cancel₀ hh'.ne']
    rw [scale a (hb.trans hab), scale b hb, scale (a+b) (by linarith), ← add_assoc,
      ← mul_sub, ← mul_sub, mul_left_comm v, mul_left_comm u]
    exact mul_le_mul_of_nonneg_left (hl _ (by positivity)).le (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ hb]
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hp)
  linarith only [hle]

end PowerOrder
