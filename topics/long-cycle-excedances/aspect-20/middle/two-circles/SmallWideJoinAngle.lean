import JoinAngle

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real

def smallWideJoinAngle (n : ℕ) : ℝ :=
  ((uniformJoinRank n:ℝ)+4/5)*π/(n:ℝ)

def smallWideJoinLog (n : ℕ) : ℝ :=
  π/tan (smallWideJoinAngle n)

/-- Bounds expressed in terms of the current exterior rank. In particular
they apply on both sides of every jump of the floor defining that rank. -/
theorem small_wide_join_rank_bounds {n : ℕ} (hn : 251 ≤ n) :
    5 ≤ uniformJoinRank n ∧
    (uniformJoinRank n:ℝ)+1/2 ≤ (191/500)*√(n:ℝ) ∧
    (337/1000)*√(n:ℝ) < (uniformJoinRank n:ℝ)+4/5 ∧
    (uniformJoinRank n:ℝ)+4/5 ≤ (401/1000)*√(n:ℝ) := by
  let z := √(n:ℝ)
  have hnR : (251:ℝ) ≤ n := by exact_mod_cast hn
  have hz : (79/5:ℝ) ≤ z :=
    (Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)).mpr (by linarith only [hnR])
  have hUpper : (uniformJoinRank n:ℝ) ≤ (7/20:ℝ)*z := Nat.floor_le (by positivity)
  have hLower : (7/20:ℝ)*z < (uniformJoinRank n:ℝ)+1 := Nat.lt_floor_add_one _
  have hRank : 5 ≤ uniformJoinRank n :=
    Nat.le_floor (show (5:ℝ) ≤ (7/20)*z by linarith only [hz])
  exact ⟨hRank,by linarith only [hz,hUpper],by linarith only [hz,hLower],
    by linarith only [hz,hUpper]⟩

/-- Geometry of the four-fifths phase sample for every lower old size. -/
theorem small_wide_join_geometry {n : ℕ} (hn : 251 ≤ n) :
    0 < smallWideJoinAngle n ∧ smallWideJoinAngle n < 2/25 ∧
    (12/5)*√(n:ℝ) < smallWideJoinLog n ∧
    smallWideJoinLog n < (n:ℝ)/((uniformJoinRank n:ℝ)+4/5) ∧
    (smallWideJoinLog n)^2+π^2 < (n:ℝ)*π^2 := by
  let z := √(n:ℝ)
  let a := (uniformJoinRank n:ℝ)+4/5
  let θ := smallWideJoinAngle n
  let b := smallWideJoinLog n
  have hnR : (251:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith only [hnR]
  have hz₂ : z^2 = n := sq_sqrt hn₀.le
  have hz : (79/5:ℝ) ≤ z :=
    (Real.le_sqrt (by norm_num) hn₀.le).mpr (by linarith only [hnR])
  have hz₀ : 0 < z := by linarith only [hz]
  have ha₀ : 0 < a := by dsimp only [a]; positivity
  obtain ⟨_,_,haLo,haHi⟩ := small_wide_join_rank_bounds hn
  have hθ₀ : 0 < θ := div_pos (mul_pos ha₀ pi_pos) hn₀
  have hθz : θ*z = (a/z)*π := by
    change a*π/(n:ℝ)*z = _
    rw [←hz₂]
    field_simp [hz₀.ne']
  have hθzLo : (337/1000:ℝ)*π < θ*z := by
    rw [hθz]
    exact mul_lt_mul_of_pos_right ((lt_div_iff₀ hz₀).mpr haLo) pi_pos
  have hθzHi : θ*z ≤ (401/1000:ℝ)*π := by
    rw [hθz]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hz₀).mpr haHi) pi_pos.le
  have hπhi : π ≤ (22/7:ℝ) := by linarith only [pi_lt_d6]
  have hθcap : θ < 2/25 := by
    have hm := mul_le_mul_of_nonneg_left hz hθ₀.le
    linarith only [hm,hθzHi,hπhi]
  have hhalf : θ < π/2 := by linarith only [hθcap,pi_gt_three]
  have hs₀ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith only [hhalf,pi_pos])
  have hθsq : θ^2 ≤ (2/25:ℝ)^2 := pow_le_pow_left₀ hθ₀.le hθcap.le 2
  have hsine : (99/100:ℝ)*θ < sin θ := by
    have hθcube := mul_le_mul_of_nonneg_left hθsq hθ₀.le
    have ht := sin_gt_sub_cube hθ₀
    nlinarith only [ht,hθcube,hθ₀]
  have hzsine : 1 < sin θ*z := by
    have h := mul_lt_mul_of_pos_right hsine hz₀
    nlinarith only [h,hθzLo,pi_gt_d4]
  have hmid : 1 < (n:ℝ)*sin θ^2 := by
    have hp : 0 < sin θ*z+1 := by linarith only [hzsine]
    have hs : (1:ℝ)^2 < (sin θ*z)^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hzsine) hp]
    rw [mul_pow,hz₂] at hs
    nlinarith only [hs]
  have hcos : (99/100:ℝ) < cos θ := by
    linarith only [hθsq,one_sub_sq_div_two_le_cos (x:=θ)]
  have hbLo : (12/5)*z < b := by
    have hlo := mul_le_mul_of_nonneg_right (sin_le hθ₀.le) hz₀.le
    have hhi := mul_lt_mul_of_pos_left hcos pi_pos
    have h : (12/5)*z*sin θ < π*cos θ := by
      nlinarith only [hlo,hθzHi,hhi,pi_pos]
    change (12/5)*z < π/tan θ
    rw [tan_eq_sin_div_cos,div_div_eq_mul_div]
    exact (lt_div_iff₀ hs₀).mpr h
  have hbHi : b < (n:ℝ)/a := by
    have hx : π/tan θ < π/θ :=
      div_lt_div_of_pos_left pi_pos hθ₀ (lt_tan hθ₀ hhalf)
    have he : π/θ = (n:ℝ)/a := by
      change π/(a*π/(n:ℝ)) = _
      rw [div_div_eq_mul_div]
      field_simp [ha₀.ne',pi_ne_zero]
    exact hx.trans_eq he
  have hmult : b*sin θ = π*cos θ := by
    change (π/tan θ)*sin θ = _
    rw [tan_eq_sin_div_cos,div_div_eq_mul_div,div_mul_cancel₀ _ hs₀.ne']
  have hnorm : (b^2+π^2)*sin θ^2 = π^2 := calc
    _ = (b*sin θ)^2+(π*sin θ)^2 := by ring
    _ = _ := by rw [hmult,mul_pow,mul_pow,←mul_add,cos_sq_add_sin_sq,mul_one]
  have hscaled : π^2 < ((n:ℝ)*π^2)*sin θ^2 := by
    calc
      _ < π^2*((n:ℝ)*sin θ^2) := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hmid (pow_pos pi_pos 2)
      _ = _ := by ring
  refine ⟨hθ₀,hθcap,hbLo,hbHi,?_⟩
  change b^2+π^2 < (n:ℝ)*π^2
  by_contra! hm
  have hle := mul_le_mul_of_nonneg_right hm (sq_nonneg (sin θ))
  rw [hnorm] at hle
  exact (not_lt_of_ge hle) hscaled

theorem small_wide_join_height {n k : ℕ} (hn : 251 ≤ n) (haspect : 20*k ≤ n) :
    10*√(k:ℝ) < smallWideJoinLog n := by
  have h20 : (20:ℝ)*(k:ℝ) ≤ n := by exact_mod_cast haspect
  have h := sqrt_le_sqrt h20
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 20)] at h
  have hconst : (25/6:ℝ) ≤ √(20:ℝ) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hscale := mul_le_mul_of_nonneg_right hconst (sqrt_nonneg (k:ℝ))
  exact (show 10*√(k:ℝ) ≤ (12/5)*√(n:ℝ) by linarith only [h,hscale]).trans_lt
    (small_wide_join_geometry hn).2.2.1

theorem small_wide_arctan_join {n : ℕ} (hn : 251 ≤ n) :
    arctan (smallWideJoinLog n/π) = π/2-smallWideJoinAngle n := by
  obtain ⟨hpos,hsmall,_,_,_⟩ := small_wide_join_geometry hn
  have hhalf : smallWideJoinAngle n < π/2 := by linarith only [hsmall,pi_gt_three]
  have ht : 0 < tan (smallWideJoinAngle n) := hpos.trans (lt_tan hpos hhalf)
  have he : smallWideJoinLog n/π = tan (π/2-smallWideJoinAngle n) := by
    rw [smallWideJoinLog,tan_pi_div_two_sub]
    field_simp [pi_ne_zero,ht.ne']
  rw [he,arctan_tan (by linarith only [hhalf,pi_pos]) (by linarith only [hpos])]

theorem small_wide_phase_from_imag {n : ℕ} (hn : 251 ≤ n) {γ : ℝ}
    (hγ : |γ| < 12/25) :
    ((n:ℝ)+1)*smallWideJoinAngle n-γ < ((uniformJoinRank n:ℝ)+1)*π := by
  have hθ := (small_wide_join_geometry hn).2.1
  have hn₀ : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have he : (n:ℝ)*smallWideJoinAngle n = ((uniformJoinRank n:ℝ)+4/5)*π := by
    unfold smallWideJoinAngle
    rw [mul_comm,div_mul_cancel₀ _ hn₀]
  nlinarith only [he,hθ,(abs_lt.mp hγ).1,pi_gt_three]

#print axioms small_wide_join_rank_bounds
#print axioms small_wide_join_geometry
#print axioms small_wide_join_height
#print axioms small_wide_arctan_join
#print axioms small_wide_phase_from_imag
end OpenMathResearch.LongCycleExcedances
