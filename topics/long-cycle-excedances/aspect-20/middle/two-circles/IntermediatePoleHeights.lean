import IntermediatePolePrefix

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real
open private pole_norm_sq from NumeratorOddPoleMoment

/-- The explicit sixteen squared-ratio bounds used by the rational rectangles.
The upper height and lower value of pi maximize every retained ratio. -/
theorem normalizedOddRadius_box {s v c : ℝ} (hs : 0 ≤ s) (hsv : s ≤ v)
    (hc : 0 < c) (hcπ : c ≤ π) (i : ℕ) :
    normalizedOddRadius s i ≤ sqrt ((v^2+c^2)/(v^2 + ((2*(i:ℝ)+1)*c)^2)) := by
  let p : ℝ := 2*(i:ℝ)+1
  have hp : 1 ≤ p := by dsimp [p]; linarith only [show 0 ≤ (i:ℝ) by positivity]
  have hp0 : 0 < p := by linarith only [hp]
  have hr : (numeratorRadius s)^2 = s^2+π^2 := Real.sq_sqrt (by positivity)
  have hden : ‖numeratorPole s (i:ℤ)‖^2 = s^2+(p*π)^2 := by
    simpa only [p,Int.cast_natCast] using pole_norm_sq s (i:ℤ)
  have hden' : 0 < s^2+(p*π)^2 := by positivity
  have hv : 0 < v^2+(p*c)^2 := by positivity
  have hscaled : s*c ≤ v*π := mul_le_mul hsv hcπ hc.le (hs.trans hsv)
  have hscaled₂ := pow_le_pow_left₀ (mul_nonneg hs hc.le) hscaled 2
  have htwo : 0 ≤ p^2-1 := by nlinarith only [hp,sq_nonneg (p-1)]
  apply Real.le_sqrt_of_sq_le
  change (numeratorRadius s/‖numeratorPole s (i:ℤ)‖)^2 ≤ (v^2+c^2)/(v^2+(p*c)^2)
  rw [div_pow,hr,hden]
  apply (div_le_div_iff₀ hden' hv).mpr
  nlinarith only [mul_nonneg htwo (sub_nonneg.mpr hscaled₂)]

/-- A single upper bound for the scale multiplying the squared-pole tail. -/
theorem normalizedOddRadius_tail_scale {s v c : ℝ} (hs : 0 ≤ s) (hsv : s ≤ v)
    (hc : 0 < c) (hcπ : c ≤ π) :
    (numeratorRadius s/π)^2 ≤ 1+v^2/c^2 := by
  have h := pow_le_pow_left₀ (div_nonneg hs pi_pos.le)
    (show s/π ≤ v/c from div_le_div₀ (hs.trans hsv) hsv hc hcπ) 2
  simp only [div_pow] at h ⊢
  have hr : (numeratorRadius s)^2 = s^2+π^2 := Real.sq_sqrt (by positivity)
  rw [hr,add_div,div_self (pow_ne_zero _ pi_ne_zero)]
  linarith only [h]

#print axioms normalizedOddRadius_box
#print axioms normalizedOddRadius_tail_scale
end OpenMathResearch.LongCycleExcedances
