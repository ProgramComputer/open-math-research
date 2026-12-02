import PrimitivePoleKernel
import TwoCycleKernels
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real
open private primitive_pole_radius from PrimitivePoleKernel

/-- For each physical scaled pole select the exponent of the fixed rational
kernel from the old size and the actual degree of that pole. -/
theorem two_cycle_power_kernel {n m d : ℕ} (hd : 0 < d) (hm : 2*d ≤ m)
    (hdegree : d*n ≤ 96*m) (q : ℤ) {θ : ℝ} (hS : 0 < sin θ)
    (hangle : 6/5 ≤ (n:ℝ)*sin θ^2) :
    ‖primitiveAngularPole q θ‖^m ≤ twoCycleKernel d (primitiveOddNumber q) := by
  let a := primitiveOddNumber q
  have ha : 0 ≤ a^2-1 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)) (primitive_odd_abs_ge_one q) 2
    simpa only [one_pow,sq_abs,sub_nonneg] using h
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm' : 2*(d:ℝ) ≤ m := by exact_mod_cast hm
  have hmass : (d:ℝ)/80 ≤ (m:ℝ)*sin θ^2 := by
    have hdeg : (d:ℝ)*n ≤ 96*(m:ℝ) := by exact_mod_cast hdegree
    have h₁ := mul_le_mul_of_nonneg_right hdeg (sq_nonneg (sin θ))
    have h₂ := mul_le_mul_of_nonneg_left hangle hd'.le
    linarith only [h₁,h₂]
  have hcv : (a^2-1)/160 ≤ ((m:ℝ)/(2*d))*((a^2-1)*sin θ^2) := by
    have h := mul_le_mul_of_nonneg_right hmass ha
    field_simp
    linarith only [h]
  obtain ⟨hr,hs⟩ := primitive_pole_radius q hS
  have hp := primitive_pow_bernoulli hr (mul_nonneg ha (sq_nonneg _)) hs hd hm'
    (div_nonneg ha (by norm_num : (0:ℝ) ≤ 160)) hcv
  rw [Real.rpow_natCast] at hp
  apply hp.trans_eq
  unfold twoCycleKernel
  rw [←inv_pow]
  congr 1
  change (1+(a^2-1)/160)⁻¹ = 160/(159+a^2)
  rw [show 1+(a^2-1)/160 = (159+a^2)/160 by ring,inv_div]

#print axioms two_cycle_power_kernel
end OpenMathResearch.LongCycleExcedances
