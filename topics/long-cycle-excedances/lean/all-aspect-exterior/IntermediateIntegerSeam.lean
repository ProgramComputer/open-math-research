import ExteriorIntegerSeam
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real
open private front_log_scale from FrontModulusJoin

/-- At the first integer angular sample, the middle determinant sine threshold
already holds throughout the intermediate row range. -/
theorem intermediate_integer_seam_geometry {n : ℕ} (hn : 144 ≤ n) :
    0 < exteriorIntegerSeamAngle n ∧ exteriorIntegerSeamAngle n < 1/8 ∧
    6/5 < (n:ℝ)*sin (exteriorIntegerSeamAngle n)^2 ∧
    exteriorIntegerSeamLog n < (n:ℝ)/((uniformJoinRank n:ℝ)+1) := by
  let z := sqrt (n:ℝ)
  let a := (uniformJoinRank n:ℝ)+1
  let θ := exteriorIntegerSeamAngle n
  have hn' : (144:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith only [hn']
  have hz₂ : z^2 = n := sq_sqrt hn₀.le
  have hzₘ : (12:ℝ) ≤ z := by
    apply (le_sqrt (by norm_num) hn₀.le).mpr
    norm_num
    exact hn
  have hz₀ : 0 < z := by linarith only [hzₘ]
  have hfloorUpper : (uniformJoinRank n:ℝ) ≤ (7/20:ℝ)*z :=
    Nat.floor_le (by positivity)
  have ha₀ : 0 < a := by dsimp only [a]; positivity
  have ha₁ : (7/20:ℝ)*z < a := Nat.lt_floor_add_one _
  have ha₂ : a ≤ (13/30:ℝ)*z := by dsimp only [a]; linarith only [hfloorUpper,hzₘ]
  have hθpos : 0 < θ := div_pos (mul_pos ha₀ pi_pos) hn₀
  have hθz : θ*z = (a/z)*π := by
    change a*π/(n:ℝ)*z = _
    rw [←hz₂]
    field_simp [hz₀.ne']
  have hθz₁ : (7/20:ℝ)*π < θ*z := by
    rw [hθz]
    exact mul_lt_mul_of_pos_right ((lt_div_iff₀ hz₀).mpr ha₁) pi_pos
  have hθz₂ : θ*z ≤ (13/30:ℝ)*π := by
    rw [hθz]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hz₀).mpr ha₂) pi_pos.le
  have hθsmall : θ < 1/8 := by
    have hupper : θ*12 ≤ θ*z := mul_le_mul_of_nonneg_left hzₘ hθpos.le
    linarith only [hupper,hθz₂,pi_lt_d2]
  have hθhalf : θ < π/2 := by linarith only [hθsmall,pi_gt_three]
  have hs₁ : (383/384:ℝ)*θ < sin θ := by
    have hθsq : θ^2 ≤ (1/8:ℝ)^2 :=
      pow_le_pow_left₀ hθpos.le hθsmall.le 2
    have hθcube := mul_le_mul_of_nonneg_left hθsq hθpos.le
    have ht := sin_gt_sub_cube hθpos
    nlinarith only [ht,hθcube,hθpos]
  have hzsin : (137/125:ℝ) < sin θ*z := by
    have h := mul_lt_mul_of_pos_right hs₁ hz₀
    nlinarith only [h,hθz₁,pi_gt_d2]
  have hmid : 6/5 < (n:ℝ)*sin θ^2 := by
    have hs := pow_lt_pow_left₀ hzsin (by norm_num : (0:ℝ) ≤ 137/125) (by decide : 2 ≠ 0)
    rw [mul_pow,hz₂] at hs
    nlinarith only [hs]
  have hlog : exteriorIntegerSeamLog n < (n:ℝ)/a := by
    have ht := lt_tan hθpos hθhalf
    have htan : π/tan θ < π/θ := div_lt_div_of_pos_left pi_pos hθpos ht
    have hinv : π/θ = (n:ℝ)/a := by
      change π/(a*π/(n:ℝ)) = _
      rw [div_div_eq_mul_div]
      field_simp [ha₀.ne',pi_ne_zero]
    exact htan.trans_eq hinv
  exact ⟨hθpos,hθsmall,hmid,hlog⟩

/-- At this integer sample the front modulus envelope is strictly smaller
than the sample modulus. This statement bounds the envelope itself. -/
theorem intermediate_cap_before_integer_seam {n : ℕ} (hn : 144 ≤ n) :
    (459/40:ℝ)*((uniformJoinRank n:ℝ)/((uniformJoinRank n:ℝ)+1))^n <
      exp (-exteriorIntegerSeamLog n) := by
  let h := (uniformJoinRank n:ℝ)
  have hn' : (144:ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0:ℝ) < n := by linarith
  have hs := sq_sqrt hN.le
  have hz : 12 ≤ sqrt (n:ℝ) := by
    apply (le_sqrt (by norm_num) hN.le).mpr
    norm_num
    exact hn
  have hu : h ≤ (7/20:ℝ)*sqrt n := Nat.floor_le (by positivity)
  have hl : (7/20:ℝ)*sqrt n < h+1 := Nat.lt_floor_add_one _
  have hh : 0 < h := by linarith only [hl,hz]
  have hrad : h+1 ≤ (13/30:ℝ)*sqrt n := by linarith only [hu,hz]
  have hbudget : (h+1)^2 ≤ (13/30:ℝ)^2*n := by
    have sq := pow_le_pow_left₀ (by positivity) hrad 2
    rwa [mul_pow,hs] at sq
  have hprod : 0 < (h+1/2)*(h+1) := by positivity
  have gap : (n:ℝ)/(h+1/2) - n/(h+1) = (n/2:ℝ)/((h+1/2)*(h+1)) := by
    field_simp
    ring
  have pay : 5/2 < (n/2:ℝ)/((h+1/2)*(h+1)) := by
    apply (lt_div_iff₀ hprod).2
    nlinarith only [hbudget,hh,hN]
  rw [← gap] at pay
  have midpoint := mul_le_mul_of_nonneg_left (front_log_midpoint hh) hN.le
  rw [mul_one_div] at midpoint
  have hlog : log (h/(h+1)) = -log (1+1/h) := by
    rw [← log_inv]
    congr 1
    field_simp
  have hfront : 0 < (459/40:ℝ)*(h/(h+1))^n := by positivity
  apply (log_lt_iff_lt_exp hfront).mp
  rw [log_mul (by norm_num) (by positivity),log_pow,hlog]
  have seam : exteriorIntegerSeamLog n < (n:ℝ)/(h+1) :=
    (intermediate_integer_seam_geometry hn).2.2.2
  nlinarith only [front_log_scale,seam,midpoint,pay]

#print axioms intermediate_integer_seam_geometry
#print axioms intermediate_cap_before_integer_seam
end OpenMathResearch.LongCycleExcedances
