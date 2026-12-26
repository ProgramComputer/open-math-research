import BendSize

noncomputable section
namespace CellAverage

theorem bend_unit {n : ℕ} {c d : ℝ} (hn : 2 ≤ n) (hd : 0 < d) (hi : d < c)
    (h : c * capacity n < 1) : 0 ≤ bend n c d ∧ bend n c d < 1 := by
  have hc := hd.trans hi
  have h6 : 6*c < 1 := by
    linarith only [h,mul_le_mul_of_nonneg_left (shrink_capacity hn).1 hc.le]
  have c1 : 0 < 1-c := by linarith
  have d1 : 0 < 1-d := by linarith
  have d6 : 0 < 1-6*d := by linarith
  have a : (2:ℝ) ≤ n := by exact_mod_cast hn
  have lo : 0 < (n:ℝ)-1 := by linarith
  have mid : 0 < 2*(n:ℝ)-1 := by linarith
  have z := sub_pos.mpr ((mul_lt_mul_of_pos_left (shrink_capacity hn).2 hc).trans h)
  have y := sub_pos.mpr h
  unfold bend
  constructor
  · positivity
  apply (div_lt_one (by positivity)).mpr
  apply lt_of_mul_lt_mul_left _ c1.le
  let T := (2*(n:ℝ)+1)*(2*(n:ℝ)-1)
  have v := mul_lt_mul_of_pos_right (bend_factor a hc h6) (mul_pos c1 y)
  have u := mul_le_mul_of_nonneg_left (bend_compare hn hc h hi)
    (show 0 ≤ 2*(1-c)^2*T by unfold T;positivity)
  have x := show 0 < 3*(1-c*capacity n)*d*(1+c)*(n:ℝ)*((n:ℝ)-1)*(1-c) by positivity
  unfold T at u
  linarith only [x,v,u]

end CellAverage
