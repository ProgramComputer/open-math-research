import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real

/-- Radius power needed for vertical transport at the four-fifths sample. -/
theorem lower_aspect13_radius_power {n k : ℕ} {s r : ℝ} (ha : 13*k ≤ n)
    (hs : (12/5:ℝ)*√(n:ℝ) < s) (hr : 0 ≤ r)
    (hrsq : r^2 = s^2+π^2) : (r/s)^(k-1) ≤ 15/14 := by
  have hn₀ : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hs₀ : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hr₀ : 0 < r := by nlinarith only [hr,hrsq,sq_nonneg s,sq_pos_of_pos pi_pos]
  have hsSq : (144/25:ℝ)*n ≤ s^2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ (12/5:ℝ)*√(n:ℝ) by positivity) hs.le 2
    rw [mul_pow,sq_sqrt hn₀] at h
    norm_num at h
    exact h
  have haR : (13:ℝ)*k ≤ n := by exact_mod_cast ha
  have hm : ((k-1:ℕ):ℝ) ≤ k := by exact_mod_cast (Nat.sub_le k 1)
  have hm₀ : 0 ≤ ((k-1:ℕ):ℝ) := Nat.cast_nonneg _
  have hmSq : (1872/25:ℝ)*((k-1:ℕ):ℝ) ≤ s^2 := by
    linarith only [haR,hm,hsSq]
  have hπ : π ≤ (22/7:ℝ) := by linarith only [pi_lt_d6]
  have hπSq := pow_le_pow_left₀ pi_pos.le hπ 2
  have hratio : (r/s)^2 = 1+π^2/s^2 := by
    rw [div_pow,hrsq,add_div,div_self (pow_ne_zero _ hs₀.ne')]
  have hlog : 2*log (r/s) ≤ π^2/s^2 := by
    have h := log_le_sub_one_of_pos (show 0 < 1+π^2/s^2 by positivity)
    rw [←hratio,log_pow] at h
    norm_num at h
    rw [hratio] at h
    linarith only [h]
  have hbudget : ((k-1:ℕ):ℝ)*log (r/s) ≤ 1/15 := by
    have hscale := mul_le_mul_of_nonneg_left hlog hm₀
    have hnum := mul_le_mul_of_nonneg_left hπSq hm₀
    have hdiv : ((k-1:ℕ):ℝ)*π^2/s^2 ≤ 2/15 := by
      apply (div_le_iff₀ (pow_pos hs₀ _)).mpr
      linarith only [hnum,hmSq,hm₀]
    rw [mul_div_assoc] at hdiv
    linarith only [hscale,hdiv]
  rw [←exp_log (div_pos hr₀ hs₀),←exp_nat_mul]
  calc
    _ ≤ exp (1/15:ℝ) := exp_le_exp.mpr (by
      simpa only [exp_log (div_pos hr₀ hs₀)] using hbudget)
    _ ≤ _ := (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

/-- The uniform gamma mesh bound, normalized for the principal half chord. -/
theorem lower_aspect13_phase_mesh {n k : ℕ} {s D : ℝ} (hn : 251 ≤ n) (hk : 13 ≤ k)
    (hs : (12/5:ℝ)*√(n:ℝ) < s)
    (hmesh : D ≤ 1/s+2/(5*√((k-1:ℕ):ℝ))) :
    π*(15/14)*D < 12/25 := by
  have hnR : (251:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hs₀ : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hsSq : (144/25:ℝ)*n ≤ s^2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ (12/5:ℝ)*√(n:ℝ) by positivity) hs.le 2
    rw [mul_pow,sq_sqrt hn₀] at h
    norm_num at h
    exact h
  have hs38 : (38:ℝ) ≤ s := le_of_sq_le_sq (by linarith) hs₀.le
  have hm : (12:ℝ) ≤ ((k-1:ℕ):ℝ) := by exact_mod_cast (show 12 ≤ k-1 by omega)
  have hz : (45/13:ℝ) ≤ √((k-1:ℕ):ℝ) :=
    (le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by linarith)
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 38) hs38
  have h₂ : 2/(5*√((k-1:ℕ):ℝ)) ≤ 26/225 := calc
    _ ≤ 2/(5*(45/13:ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (mul_le_mul_of_nonneg_left hz (by norm_num))
    _ = _ := by norm_num
  have hD : D ≤ (1/38:ℝ)+26/225 := by linarith only [hmesh,h₁,h₂]
  have hπ : π ≤ (22/7:ℝ) := by linarith only [pi_lt_d6]
  calc
    _ ≤ π*(15/14)*((1/38:ℝ)+26/225) :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    _ ≤ (22/7:ℝ)*(15/14)*((1/38:ℝ)+26/225) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hπ (by norm_num)) (by norm_num)
    _ < _ := by norm_num

#print axioms lower_aspect13_radius_power
#print axioms lower_aspect13_phase_mesh
end RepositoryQuotientAudit
