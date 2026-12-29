import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-step bound for the retained sum of synthetic item values.
At zero remaining capacity the auxiliary slope is set to one, which
keeps the same bound valid for items whose size can vanish. -/

noncomputable section
namespace Risky

def slope (w r : ℝ) : ℝ :=
  if r ≤ 0 then 1 else Real.exp (min 0 ((w-1)/r))

def F (z r : ℝ) : ℝ := max 1 z + r * slope z r

theorem slope_nonneg (w r : ℝ) : 0 ≤ slope w r := by
  unfold slope
  split
  · exact zero_le_one
  · exact (Real.exp_pos _).le

theorem slope_le_one (w r : ℝ) : slope w r ≤ 1 := by
  unfold slope
  split
  · exact le_rfl
  · exact Real.exp_le_one_iff.mpr (min_le_left _ _)

theorem slope_bound (w r : ℝ) : |slope w r| ≤ 1 := by
  rw [abs_of_nonneg (slope_nonneg w r)]
  exact slope_le_one w r

theorem dominates (z r : ℝ) (hr : 0 ≤ r) : z ≤ F z r := by
  exact (le_max_right 1 z).trans (le_add_of_nonneg_right
    (mul_nonneg hr (slope_nonneg _ _)))

theorem initial : F 0 1 = 1 + Real.exp (-1) := by
  norm_num [F, slope, min_def, max_def]

theorem factor : 1 + Real.exp (-1) ≤ 3/2 := by
  rw [Real.exp_neg]
  have h : (Real.exp 1)⁻¹ ≤ 1/2 := by
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
    linarith only [Real.add_one_le_exp 1]
  linarith only [h]

private theorem slope_high (w r : ℝ) (hw : 1 ≤ w) : slope w r = 1 := by
  unfold slope
  split
  · rfl
  next h =>
    rw [min_eq_left (div_nonneg (sub_nonneg.mpr hw) (le_of_not_ge h)), Real.exp_zero]

private theorem slope_low {w r : ℝ} (hw : w ≤ 1) (hr : 0 < r) :
    slope w r = Real.exp ((w-1)/r) := by
  rw [slope, ite_eq_right hr.not_ge, min_eq_right
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) hr.le)]

/-- For fixed value, the secant slope from zero increases with capacity. -/
private theorem secant {w t r : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) :
    F w t ≤ max 1 w + t * slope w r := by
  rcases ht.eq_or_lt with e | ht
  · rw [← e, F, zero_mul, zero_mul]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ ht.le
  rcases le_total 1 w with h | h
  · rw [slope_high _ _ h, slope_high _ _ h]
  have hr := lt_of_lt_of_le ht htr
  rw [slope_low h ht, slope_low h hr, Real.exp_le_exp]
  apply (div_le_div_iff₀ ht hr).mpr
  exact mul_le_mul_of_nonpos_left htr (sub_nonpos.mpr h)

private theorem linear_bound {z r : ℝ} (hr : 0 ≤ r) : z + r ≤ F z r := by
  rcases hr.eq_or_lt with e | hr
  · rw [← e, add_zero]
    exact dominates _ _ le_rfl
  rcases le_total 1 z with h | h
  · rw [F, slope_high _ _ h, mul_one, max_eq_right h]
  rw [F, max_eq_left h, slope_low h hr]
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((z-1)/r)) hr.le
  rw [mul_add, mul_div_cancel₀ _ hr.ne', mul_one] at h1
  linarith only [h1]

/-- At the post-insertion value, direct the secant back by the whole
synthetic increment. The exponential tangent pays for this shift. -/
private theorem shift {z r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) :
    max 1 (z+a) + (r-a) * slope (z+a) r ≤ F z r := by
  rcases le_total 1 (z+a) with h | h
  · rw [max_eq_right h, slope_high _ _ h, mul_one]
    linarith only [linear_bound (z := z) hr]
  have hz : z ≤ 1 := by linarith only [h, ha]
  rw [F, max_eq_left h, max_eq_left hz]
  rcases hr.eq_or_lt with e | hr
  · rw [← e, slope, ite_eq_left le_rfl, mul_one, zero_mul]
    linarith only [ha]
  rw [slope_low h hr, slope_low hz hr]
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-a/r)) hr.le
  rw [mul_add, mul_div_cancel₀ _ hr.ne', mul_one, neg_add_eq_sub] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((z+a-1)/r)).le
  rw [mul_assoc, ← Real.exp_add, ← add_div, show -a + (z+a-1) = z-1 by ring] at h2
  exact add_le_add_right h2 _

theorem oneStep {z r a s : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : 0 ≤ a) (hs : 0 ≤ s) :
    (if s ≤ r then F (z+a) (r-s) else 0) ≤
      F z r + slope (z+a) r * ((if s ≤ 1 then a else 0) - min s 1) := by
  by_cases h : s ≤ r
  · have hs1 := h.trans hr1
    rw [ite_eq_left h, ite_eq_left hs1, min_eq_left hs1]
    have h1 := secant (w := z+a) (sub_nonneg.mpr h) (sub_le_self r hs)
    linarith only [h1, shift (z := z) hr ha]
  rw [ite_eq_right h]
  have hm : -1 ≤ (if s ≤ 1 then a else 0) - min s 1 := by
    split <;> linarith only [min_le_right s 1, ha]
  have h1 := mul_le_mul_of_nonneg_left hm (slope_nonneg (z+a) r)
  have h2 : 1 ≤ F z r := (le_max_left 1 z).trans
    (le_add_of_nonneg_right (mul_nonneg hr (slope_nonneg _ _)))
  linarith only [h1, h2, slope_le_one (z+a) r]

end Risky
end
