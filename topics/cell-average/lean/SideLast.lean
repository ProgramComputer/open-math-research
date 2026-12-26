import SidePole

noncomputable section
namespace CellAverage

private theorem compare_last {M K c d : ℝ} (hm : 1 < M) (hk : 0 < K)
    (lt : K < M) (hd : 0 < d) (dc : d ≤ c) (pc : c*M < 1) :
    c*d*(M/(1-d*M))*(1/(1-c)) ≤
      c*d*(1/(1-d))*(M/(1-c*M)-K/(1-c*K)) + K/((M-1)*(M-K)) := by
  have pm := zero_lt_one.trans hm
  have hc := hd.trans_le dc
  have pd := (mul_le_mul_of_nonneg_right dc pm.le).trans_lt pc
  have lc : 0 < 1-c := sub_pos.mpr ((lt_mul_of_one_lt_right hc hm).trans pc)
  have ld : 0 < 1-d := sub_pos.mpr (dc.trans_lt (sub_pos.mp lc))
  have pk := sub_pos.mpr ((mul_lt_mul_of_pos_left lt hc).trans pc)
  have e : (1-d)*(1-c*M) ≤ (1-d*M)*(1-c) := by
    linarith only [mul_nonneg (sub_nonneg.mpr dc) (sub_nonneg.mpr hm.le)]
  have a : c*d*(M/(1-d*M))*(1/(1-c)) ≤ c*d*(1/(1-d))*(M/(1-c*M)) := by
    rw [mul_assoc (c*d),mul_assoc (c*d),div_mul_div_comm,div_mul_div_comm,mul_one,one_mul]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left pm.le
      (mul_pos ld (sub_pos.mpr pc)) e) (mul_pos hc hd).le
  have b : c*d*(1/(1-d))*(K/(1-c*K)) ≤ K/((M-1)*(M-K)) := by
    rw [mul_assoc (c*d),div_mul_div_comm,one_mul,← mul_div_assoc,
      div_le_div_iff₀ (mul_pos ld pk) (mul_pos (sub_pos.mpr hm) (sub_pos.mpr lt))]
    have v : d*(M-1) ≤ 1-d := by linarith only [pd]
    have w : c*(M-K) ≤ 1-c*K := by linarith only [pc]
    have t := mul_le_mul v w (mul_pos hc (sub_pos.mpr lt)).le ld.le
    linarith only [mul_le_mul_of_nonneg_right t hk.le]
  rw [mul_sub]
  linarith only [a,b]

theorem sideWeight_last {m : ℕ} {c d : ℝ} (hm : 0 < m)
    (hd : 0 < d) (dc : d ≤ c) (pc : c*capacity (2*m) < 1) :
    sideWeight (2*m) c d m < sideWeight (2*m) c d 0 + 1/(4*(m:ℝ)) := by
  have t : capacity 0 = 1 := by norm_num [capacity]
  have u := side_cap_lt (show 0 < 2*m by omega)
  rw [t] at u
  have v := side_cap_lt (show 2*m-2 < 2*m by omega)
  have z := compare_last u (capacity_pos _) v hd dc pc
  unfold sideWeight
  rw [ite_eq_left (show m=2*m/2 by omega),sub_zero,Nat.sub_self,
    ite_eq_right (show 0 ≠ 2*m/2 by omega),mul_zero,Nat.sub_zero]
  simp only [kernelValue,t,mul_one]
  apply z.trans_lt
  apply add_lt_add_right
  have p : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [div_lt_div_iff₀ (mul_pos (sub_pos.mpr u) (sub_pos.mpr v)) (by positivity)]
  unfold capacity
  rw [Nat.cast_sub (show 2 ≤ 2*m by omega)]
  push_cast
  linarith only [p,sq_nonneg (m:ℝ)]

end CellAverage
