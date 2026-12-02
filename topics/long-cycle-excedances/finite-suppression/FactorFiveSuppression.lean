import WeightedOriginalRatios

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles Real

private theorem window_mesh {n j : ℕ} (h : j ≤ ⌊sqrt (n:ℝ)/2⌋₊) : 4*j^2 ≤ n := by
  have hr : (j:ℝ) ≤ sqrt (n:ℝ)/2 := (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg j : (0:ℝ)≤j) hr 2
  have hn := sq_sqrt (Nat.cast_nonneg n : (0:ℝ)≤n)
  exact_mod_cast (show (4:ℝ)*(j:ℝ)^2 ≤ n by nlinarith only [sq,hn])

/-- Away from the short exceptional size intervals, the uniform
weighted coefficient ratio already supplies the geometric suppression. -/
theorem small_row_suppression_of_exp {n k h : ℕ} (hn : 251 ≤ n)
    (hk : 2 ≤ k) (hkn : k ≤ n) (hh : 0<h) (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊)
    (hExp : 750*((h:ℝ)+1)/h < exp ((n:ℝ)/((h:ℝ)+1)^2)) :
    let α (p : ℕ) := (enumerator n k).coeff p/(p:ℝ)^n
    max (α h/α (h+1)) (α (h+1)/α h)*exp (-((n:ℝ)/((h:ℝ)+1)^2)) < 1/150 := by
  dsimp only
  have m : (h:ℝ) ≤ 7/20*sqrt (n:ℝ) := (Nat.cast_le.mpr hH).trans (Nat.floor_le (by positivity))
  have root : 10 ≤ sqrt (n:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by
    norm_num
    exact_mod_cast (show 100 ≤ n by omega))
  have hm : h+1 ≤ ⌊sqrt (n:ℝ)/2⌋₊ := Nat.le_floor (by push_cast; linarith only [m,root])
  have r := original_weighted_coefficient_ratio (n:=n) (p:=h) (q:=h+1) (by omega)
    hk hkn hh (by omega) (window_mesh (by omega))
  have t := original_weighted_coefficient_ratio (n:=n) (p:=h+1) (q:=h) (by omega)
    hk hkn (by omega) hh (window_mesh (by omega))
  have hr : (0:ℝ)<h := Nat.cast_pos.mpr hh
  have up : 1 ≤ ((h:ℝ)+1)/h := (one_le_div hr).mpr (by linarith)
  simp only [Nat.cast_add_one,max_eq_right up] at r
  simp only [Nat.cast_add_one,max_eq_left ((div_le_one (by positivity : (0:ℝ)<h+1)).mpr
    (by linarith : (h:ℝ)≤h+1)),mul_one] at t
  have cap := max_le r (t.trans (show (5:ℝ)≤5*(((h:ℝ)+1)/h) by linarith))
  rw [exp_neg,←div_eq_mul_inv]
  apply (div_lt_iff₀ (exp_pos _)).mpr
  simp only [Nat.cast_add_one]
  apply cap.trans_lt
  calc
    5*(((h:ℝ)+1)/h) = (750*((h:ℝ)+1)/h)/150 := by ring
    _ < exp ((n:ℝ)/((h:ℝ)+1)^2)/150 := div_lt_div_of_pos_right hExp (by norm_num)
    _ = _ := by ring

#print axioms small_row_suppression_of_exp
end RepositoryQuotientAudit
