import PrincipalLatticeProduct

set_option autoImplicit false
noncomputable section

namespace OpenMathResearch.LongCycleExcedances
open Finset Real

def angularPoleRatio (θ : ℝ) (q : ℤ) : ℝ :=
  ‖(pairedPoleDenom (cos θ) (sin θ) q)⁻¹‖

theorem angular_pole_ratio_squared (θ : ℝ) (q : ℤ) :
    angularPoleRatio θ q ^ 2 = (1+((2*(q:ℝ)+1)^2-1)*sin θ^2)⁻¹ := by
  have norm_squared (C S : ℝ) : ‖pairedPoleDenom C S q‖^2 = C^2+((2*(q:ℝ)+1)*S)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [pairedPoleDenom,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    ring
  rw [angularPoleRatio,norm_inv,inv_pow,norm_squared]
  congr 1
  nlinarith only [sin_sq_add_cos_sq θ]

private theorem far_odd_abs (q : ℤ) (h₀ : q ≠ 0) (h₁ : q ≠ -1) :
    (3:ℝ) ≤ |2*(q:ℝ)+1| := by
  have h : (3:ℤ) ≤ |2*q+1| := by
    rw [le_abs]
    omega
  exact_mod_cast h

theorem large_sine_pole_ratio_sq {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) (q : ℤ)
    (h₀ : q ≠ 0) (h₁ : q ≠ -1) :
    angularPoleRatio θ q ^ 2 ≤ (169/369:ℝ)*(3/|2*(q:ℝ)+1|) := by
  let p : ℝ := |2*(q:ℝ)+1|
  have hp : 3 ≤ p := far_odd_abs q h₀ h₁
  have hp₀ : 0 < p := by linarith only [hp]
  have hSsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/13) hS 2
  have hp2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hp 2
  have hD₁ : (369/169:ℝ)*(p/3) ≤ 1+(p^2-1)*(5/13:ℝ)^2 := by
    have ht : 0 ≤ (p-3)*(25*p-48) := mul_nonneg (sub_nonneg.mpr hp) (by linarith only [hp])
    nlinarith only [ht]
  have hD₂ : 1+(p^2-1)*(5/13:ℝ)^2 ≤ 1+(p^2-1)*sin θ^2 := by
    have ht := mul_le_mul_of_nonneg_left hSsq (show 0 ≤ p^2-1 by linarith only [hp2])
    linarith only [ht]
  rw [angular_pole_ratio_squared, ← sq_abs (2*(q:ℝ)+1)]
  change (1+(p^2-1)*sin θ^2)⁻¹ ≤ (169/369:ℝ)*(3/p)
  calc
    _ ≤ ((369/169:ℝ)*(p/3))⁻¹ :=
      (inv_le_inv₀ (lt_of_lt_of_le (by positivity) (hD₁.trans hD₂)) (by positivity)).2 (hD₁.trans hD₂)
    _ = _ := by field_simp

theorem large_sine_far_pole_ratio {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) (q : ℤ)
    (h₀ : q ≠ 0) (h₁ : q ≠ -1) : angularPoleRatio θ q ≤ 7/10 := by
  have h₃ := far_odd_abs q h₀ h₁
  have h₄ : (3:ℝ)/|2*(q:ℝ)+1| ≤ 1 := (div_le_one (by linarith only [h₃])).mpr h₃
  have h := (large_sine_pole_ratio_sq hS q h₀ h₁).trans
    (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 169/369))
  apply le_of_sq_le_sq _ (by norm_num)
  nlinarith only [h]

#print axioms angular_pole_ratio_squared
#print axioms large_sine_pole_ratio_sq
#print axioms large_sine_far_pole_ratio
end OpenMathResearch.LongCycleExcedances
