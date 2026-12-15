import ScalarConvex

/-! The scalar chord defect is concave with zero boundary values.
Moving a fraction of the distance to the closer endpoint changes the
defect by at most that fraction of its current value. -/
namespace Gossip

private theorem gap_mix (n : ℕ) {s x y u v : ℝ}
    (hs : |s| ≤ n) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    u * gap n s x + v * gap n s y ≤ gap n s (u*x + v*y) := by
  have H := (F_convex (n+1)).2 (x := s+x) (y := s+y)
    (abs_le.mp (added hs hx)) (abs_le.mp (added hs hy)) hu hv huv
  simp only [smul_eq_mul] at H
  rw [show u * (s+x) + v * (s+y) = s + (u*x+v*y)
    by linarith only [congrArg (fun t => t*s) huv]] at H
  unfold gap
  linarith only [H, congrArg (fun t => t * F n s) huv]

theorem gap_nonneg (n : ℕ) {s a : ℝ} (hs : |s| ≤ n) (ha : |a| ≤ 1) :
    0 ≤ gap n s a := by
  obtain ⟨lo, hi⟩ := abs_le.mp ha
  have H := gap_mix n hs (show |(1:ℝ)| ≤ 1 by simp) (show |(-1:ℝ)| ≤ 1 by simp)
    (show 0 ≤ (1+a)/2 by linarith) (show 0 ≤ (1-a)/2 by linarith) (by ring)
  have hp : gap n s 1 = 0 := by unfold gap; rw [F_plus n hs]; ring
  have hm : gap n s (-1) = 0 := by unfold gap; rw [← sub_eq_add_neg, F_minus n hs]; ring
  rw [hp, hm, show (1+a)/2 * 1 + (1-a)/2 * (-1) = a by ring] at H
  simpa using H

private theorem gap_floor (n : ℕ) {s x z u v : ℝ} (hs : |s| ≤ n)
    (hx : |x| ≤ 1) (hz : |z| ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    u * gap n s x ≤ gap n s (u*x + v*z) :=
  (le_add_of_nonneg_right (mul_nonneg hv (gap_nonneg n hs hz))).trans
    (gap_mix n hs hx hz hu hv huv)

theorem gap_lower (n : ℕ) {s a : ℝ} (hs : |s| ≤ n) (ha : |a| ≤ 1) :
    (1-|a|) * gap n s 0 ≤ gap n s a := by
  have H := fun z (hz : |z| ≤ 1) => gap_floor n hs (show |(0:ℝ)| ≤ 1 by simp) hz
    (sub_nonneg.mpr ha) (abs_nonneg a) (by ring)
  rcases le_total 0 a with h | h
  · simpa only [abs_of_nonneg h, mul_zero, zero_add, mul_one] using H 1 (by simp)
  · simpa only [abs_of_nonpos h, mul_zero, zero_add, mul_neg_one, neg_neg] using H (-1) (by simp)

theorem gap_change (n : ℕ) {s a y b : ℝ} (hs : |s| ≤ n) (ha : |a| ≤ 1)
    (hy : |y| ≤ 1) (hb : 0 ≤ b) (hd : |y-a| ≤ b * (1-|a|)) :
    |gap n s y - gap n s a| ≤ b * gap n s a := by
  rcases hb.eq_or_lt with h0 | hb
  · rw [← h0, zero_mul] at hd
    have hya := sub_eq_zero.mp (abs_nonpos_iff.mp hd)
    simp [hya, ← h0]
  let d := (y-a)/b
  have hbd : b*d = y-a := by unfold d; field_simp
  have hr : |a| + |d| ≤ 1 := by
    rw [show |d| = |y-a|/b by unfold d; rw [abs_div, abs_of_pos hb]]
    exact add_le_of_le_sub_left ((div_le_iff₀ hb).mpr (by rw [mul_comm]; exact hd))
  refine abs_le.mpr ⟨?_, ?_⟩
  · rcases le_total b 1 with h | h
    · have H := gap_floor n hs ha ((abs_add_le a d).trans hr)
        (sub_nonneg.mpr h) hb.le (by ring)
      rw [show (1-b)*a + b*(a+d) = y by linarith only [hbd]] at H
      linarith only [H]
    · linarith only [gap_nonneg n hs hy, mul_le_mul_of_nonneg_right h (gap_nonneg n hs ha)]
  · have H := gap_floor n hs hy ((abs_sub a d).trans hr)
      (show 0 ≤ 1/(1+b) by positivity) (show 0 ≤ b/(1+b) by positivity)
      (by field_simp)
    rw [show 1/(1+b)*y + b/(1+b)*(a-d) = a by
      field_simp
      linarith only [hbd], div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at H
    linarith only [H]

end Gossip
