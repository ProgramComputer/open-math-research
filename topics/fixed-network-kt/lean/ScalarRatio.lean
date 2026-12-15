import ScalarRules

/-! A quantitative midpoint inequality from the gamma recurrence alone. -/
namespace Gossip
noncomputable section
open Real

def R (x : ℝ) := Gamma (x+1/2)^2 / (x * Gamma x ^ 2)

theorem R_pos {x : ℝ} (hx : 0 < x) : 0 < R x := by
  have := Gamma_pos_of_pos hx
  have := Gamma_pos_of_pos (show 0 < x+1/2 by positivity)
  unfold R
  positivity

theorem R_le {x : ℝ} (hx : 0 < x) : R x ≤ 1 := by
  have gx := Gamma_pos_of_pos hx
  have gy := Gamma_pos_of_pos (show 0 < x+1 by positivity)
  have gm := Gamma_pos_of_pos (show 0 < x+1/2 by positivity)
  rw [R, div_le_one (by positivity), show x*Gamma x ^ 2 = Gamma x * Gamma (x+1) by
    rw [Gamma_add_one hx.ne']; ring]
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_mul gx.ne' gy.ne']
  have h := convexOn_log_Gamma.2 (x := x) (y := x+1) hx (by linarith : 0 < x+1)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [Function.comp_apply, smul_eq_mul] at h
  rw [show 1/2*x+1/2*(x+1)=x+1/2 by ring] at h
  push_cast
  linarith

private theorem shift {x : ℝ} (hx : 0 < x) :
    R (x+1) = R x + (1/(4*x) - 1/(4*(x+1))) * R x := by
  unfold R
  rw [show x+1+1/2=x+1/2+1 by ring, Gamma_add_one (show x+1/2 ≠ 0 by positivity),
    Gamma_add_one hx.ne']
  have := Gamma_pos_of_pos hx
  field_simp
  ring

private theorem telescope {x : ℝ} (hx : 0 < x) (m : ℕ) :
    R x + (1/(4*x) - 1/(4*(x+m))) * R x ≤ R (x+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have d : 0 ≤ 1/(4*x) - 1/(4*(x+m)) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    have le : R x ≤ R (x+m) := le_trans (le_add_of_nonneg_right (mul_nonneg d (R_pos hx).le)) ih
    have p : 0 ≤ 1/(4*(x+m)) - 1/(4*(x+m+1)) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
    rw [Nat.cast_succ, ← add_assoc, shift (show 0 < x+m by positivity)]
    linarith only [ih, mul_le_mul_of_nonneg_left le p]

theorem R_strict {x t : ℝ} (hx : 0 < x) (ht : 1 ≤ t) (hxt : x ≤ t) :
    R x ≤ 1 - 1/(9*t) := by
  obtain ⟨m,hm⟩ := exists_nat_gt x
  have p : 1/(8*t) ≤ 1/(4*x) - 1/(4*(x+m)) := by
    have a : 1/(8*t) ≤ 1/(8*x) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have b : 1/(4*(x+m)) ≤ 1/(8*x) := one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith only [a,b,show 1/(4*x) = 2 * (1/(8*x)) by ring]
  have h : R x + 1/(8*t) * R x ≤ 1 := by
    exact (add_le_add_right (mul_le_mul_of_nonneg_right p (R_pos hx).le) _).trans
      ((telescope hx m).trans (R_le (by positivity)))
  have ht' : 0 < t := by linarith
  field_simp at h ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (R_le hx))]

end
end Gossip
