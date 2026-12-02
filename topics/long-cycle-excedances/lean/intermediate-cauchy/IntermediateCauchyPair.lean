import SmallCutoffAmplitude
import IntermediateCauchyDecay

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real

/-- One uniform circle-amplitude budget controls the original Fourier
coefficient and the signed contrast of the actual adjacent pair. -/
theorem intermediate_cauchy_pair {n : ℕ} {M r R U C S : ℝ}
    (hN : (n:ℝ) ≤ 10000) (hr : 0<r) (hR : r≤R) (hU : 0<U)
    (hC : |C|≤1) (hS : 0≤S) (hm : 1≤(n:ℝ)*S^2)
    (small : (10000:ℝ)^2*exp M*(r/R)^n < 1/5000) (f : ℝ → ℂ)
    (hf : ∀ y, r*‖f y‖/U ≤ 2*(10000:ℝ)^2*exp M) :
    let F := normalizedFourierIntegral f
    let W := r/(2*U)*(r/R)^n
    W*‖F n‖ < 1/25 ∧ W*‖((r:ℂ)/(R:ℂ))*F ((n:ℤ)+1)-(C:ℂ)*F n‖ < S/25 := by
  intro F W
  have hR0 := hr.trans_le hR
  let B := 2*(10000:ℝ)^2*exp M*U/r
  have hF (j : ℤ) : ‖F j‖ ≤ B := normalized_coefficient_le_sup (fun y =>
    (le_div_iff₀ hr).mpr (by linarith only [(div_le_iff₀ hU).mp (hf y)])) j
  have hW : 0≤W := by dsimp [W]; positivity
  have hW_eq : W*B=(10000:ℝ)^2*exp M*(r/R)^n := by
    dsimp only [W,B]
    field_simp <;> ring
  have small' : W*B < 1/5000 := hW_eq.trans_lt small
  have hratio : ‖(r:ℂ)/(R:ℂ)‖ ≤ 1 := by
    rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hr,abs_of_pos hR0]
    exact (div_le_one hR0).mpr hR
  have hcoeff : ‖((r:ℂ)/(R:ℂ))*F ((n:ℤ)+1)-(C:ℂ)*F n‖ ≤ 2*B := by
    apply (norm_sub_le _ _).trans
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hp := mul_le_mul hratio (hF ((n:ℤ)+1)) (norm_nonneg _) zero_le_one
    have ho := mul_le_mul hC (hF n) (norm_nonneg _) zero_le_one
    linarith
  have sine : 1/100 ≤ S := by
    have t := hm.trans (mul_le_mul_of_nonneg_right hN (sq_nonneg S))
    apply (sq_le_sq₀ (by norm_num) hS).mp
    linarith only [t]
  constructor
  · exact ((mul_le_mul_of_nonneg_left (hF n) hW).trans_lt small').trans (by norm_num)
  · have h := mul_le_mul_of_nonneg_left hcoeff hW
    linarith only [h,small',sine,show W*(2*B)=2*(W*B) by ring]

#print axioms intermediate_cauchy_pair
end OpenMathResearch.LongCycleExcedances
