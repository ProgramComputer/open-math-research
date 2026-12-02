import SmallRowScaleOrder
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real LongCycles OpenMathResearch.LongCycleExcedances
open private small_row_scale_mesh from SmallRowScaleOrder

/-- The last original exterior window is already below the earlier
five-sixths angular sample throughout the large-aspect intermediate range. -/
theorem original_window_before_fractional_phase {n k : ℕ} (hn : 1000≤n)
    (hk : 2≤k) (hkn : k≤n) :
    (23/20:ℝ)*intermediateExteriorScale n k (uniformJoinRank n) < exp (-uniformJoinLog n) := by
  let H := uniformJoinRank n
  let h := (H:ℝ)
  let z := sqrt (n:ℝ)
  have N : (1000:ℝ)≤n := by exact_mod_cast hn
  have hN : (0:ℝ)<n := by linarith only [N]
  have Z : (31:ℝ)≤z := (le_sqrt (by norm_num) hN.le).mpr (by linarith only [N])
  have up : h ≤ (7/20)*z := Nat.floor_le (by positivity)
  have hH10 : 10 ≤ H := Nat.le_floor (show (10:ℝ)≤(7/20)*z by linarith only [Z])
  have h10 : (10:ℝ)≤h := by
    change (10:ℝ)≤(H:ℝ)
    exact_mod_cast hH10
  have hpos : 0<h := by linarith only [h10]
  have outer : h+1 ≤ (39/100)*z := by linarith only [up,Z]
  have S := pow_le_pow_left₀ (by linarith only [h10] : 0≤h+1) outer 2
  have zz : z^2=(n:ℝ) := sq_sqrt hN.le
  rw [mul_pow,zz] at S
  have prod : 0<(h+1/2)*(h+5/6) := by positivity
  have gap : (n:ℝ)/(h+1/2)-n/(h+5/6)=(n/3:ℝ)/((h+1/2)*(h+5/6)) := by
    field_simp
    ring
  have pay : 2 < (n/3:ℝ)/((h+1/2)*(h+5/6)) := by
    apply (lt_div_iff₀ prod).mpr
    nlinarith only [S,hpos,hN]
  rw [←gap] at pay
  have midpoint := mul_le_mul_of_nonneg_left (front_log_midpoint hpos) hN.le
  rw [mul_one_div] at midpoint
  let θ := uniformJoinAngle n
  have anglePos : 0<θ := by dsimp [θ,uniformJoinAngle]; positivity
  have θlt : θ<exteriorIntegerSeamAngle n := by
    apply div_lt_div_of_pos_right _ hN
    apply mul_lt_mul_of_pos_right _ pi_pos
    linarith
  have ltHalf : θ<π/2 := by
    have small := (intermediate_integer_seam_geometry (by omega : 144≤n)).2.1
    linarith only [small,θlt,pi_gt_three]
  have seam : uniformJoinLog n < (n:ℝ)/(h+5/6) := by
    have s := div_lt_div_of_pos_left pi_pos anglePos (lt_tan anglePos ltHalf)
    have ident : π/θ=(n:ℝ)/(h+5/6) := by
      change π/((h+5/6)*π/(n:ℝ))=_
      rw [div_div_eq_mul_div]
      field_simp [pi_ne_zero]
    exact s.trans_eq ident
  let α := windowAlpha (enumerator n k) n
  have R := original_weighted_coefficient_ratio (p:=H) (q:=H+1) (by omega : 64≤n)
    hk hkn (Nat.cast_pos.mp hpos) (by omega) (small_row_scale_mesh (by omega) (by rfl))
  change α H/α (H+1) ≤ 5*max 1 (((H+1:ℕ):ℝ)/H) at R
  have mx : max 1 (((H+1:ℕ):ℝ)/H) ≤ 11/10 := by
    apply max_le (by norm_num)
    push_cast
    apply (div_le_iff₀ hpos).mpr
    linarith only [h10]
  have scale : (23/20:ℝ)*(α H/α (H+1)) ≤ 7 := by linarith only [R,mx]
  have envelope := mul_le_mul_of_nonneg_right scale (show 0≤(h/(h+1))^n by positivity)
  apply (show (23/20:ℝ)*intermediateExteriorScale n k H ≤ 7*(h/(h+1))^n by
    simpa only [intermediateExteriorScale,←mul_assoc] using envelope).trans_lt
  have log7 : log (7:ℝ)<2 := by
    apply (log_lt_iff_lt_exp (by norm_num)).mpr
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith only [exp_one_gt_d9, sq_nonneg (exp 1-27/10)]
  have logdiv : log (h/(h+1))= -log (1+1/h) := by
    rw [←log_inv]
    congr 1
    field_simp
  apply (log_lt_iff_lt_exp (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity),log_pow,logdiv]
  linarith only [log7,seam,midpoint,pay]

#print axioms original_window_before_fractional_phase
end RepositoryQuotientAudit
