import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real

/-- Uniform rational enclosure of the height at a small phase sample. -/
theorem phase_cotangent_height_envelope {t : ℝ} (ht : 0 < t) (hsmall : t ≤ 1/7) :
    1/t-(7/2)*t ≤ π*(cos (π*t)/sin (π*t)) ∧
    π*(cos (π*t)/sin (π*t)) ≤ 1/t-3*t := by
  let x := π*t
  have hx : 0 < x := mul_pos pi_pos ht
  have hxhalf : x ≤ 1/2 := by
    have := mul_le_mul_of_nonneg_left hsmall pi_pos.le
    dsimp only [x]
    linarith only [this,pi_lt_d4]
  have hx2 : x^2 ≤ 1/4 :=
    (pow_le_pow_left₀ hx.le hxhalf 2).trans_eq (by norm_num)
  have hx5 : x^5 ≤ x^3/4 := by
    nlinarith only [mul_le_mul_of_nonneg_left hx2 (pow_nonneg hx.le 3)]
  have absx : |x| ≤ 1 := (abs_of_pos hx).trans_le (by linarith only [hxhalf])
  have su := (abs_le.mp (Real.sin_bound absx)).2
  have cu := (abs_le.mp (Real.cos_bound absx)).2
  rw [abs_of_pos hx] at su cu
  have slo := Real.sin_ge_sub_cube hx.le
  have clo : 1-x^2/2 ≤ cos x := Real.one_sub_sq_div_two_le_cos
  have fracsin : (23/24)*x ≤ sin x := by
    nlinarith only [slo,mul_le_mul_of_nonneg_right hx2 hx.le]
  have sx : 0 < sin x := by linarith only [fracsin,hx]
  have Fxlo : (8/25)*x^3 ≤ sin x-x*cos x := by
    nlinarith only [slo,mul_le_mul_of_nonneg_left cu hx.le,hx5,pow_nonneg hx.le 3]
  have Fxhi : sin x-x*cos x ≤ (27/80)*x^3 := by
    nlinarith only [su,mul_le_mul_of_nonneg_left clo hx.le,hx5,pow_nonneg hx.le 3]
  have hnLo : (8/25)*x^2*sin x ≤ sin x-x*cos x := by
    have h := mul_le_mul_of_nonneg_left (Real.sin_le hx.le)
      (by positivity : 0 ≤ (8/25:ℝ)*x^2)
    nlinarith only [Fxlo,h]
  have hnHi : sin x-x*cos x ≤ (81/230)*x^2*sin x := by
    have h := mul_le_mul_of_nonneg_left fracsin (by positivity : 0 ≤ (81/230:ℝ)*x^2)
    nlinarith only [Fxhi,h]
  have pLo : (3:ℝ) ≤ (8/25)*π^2 := by
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14) pi_gt_d2.le 2]
  have pHi : (81/230:ℝ)*π^2 ≤ 7/2 := by
    nlinarith only [pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2]
  have vLo := mul_le_mul_of_nonneg_right pLo (mul_nonneg (sq_nonneg t) sx.le)
  have vHi := mul_le_mul_of_nonneg_right pHi (mul_nonneg (sq_nonneg t) sx.le)
  change 1/t-(7/2)*t ≤ π*(cos x/sin x) ∧ π*(cos x/sin x) ≤ 1/t-3*t
  have fLo : 3*t^2*sin x ≤ sin x-x*cos x := by
    calc
      _ ≤ ((8/25)*π^2)*(t^2*sin x) := by simpa only [mul_assoc] using vLo
      _ = (8/25)*x^2*sin x := by dsimp [x]; ring
      _ ≤ _ := hnLo
  have fHi : sin x-x*cos x ≤ (7/2)*t^2*sin x := by
    calc
      _ ≤ (81/230)*x^2*sin x := hnHi
      _ = ((81/230)*π^2)*(t^2*sin x) := by dsimp [x]; ring
      _ ≤ _ := by linarith only [vHi]
  constructor <;> field_simp [ht.ne',sx.ne']
  · dsimp only [x] at fHi ⊢
    nlinarith only [fHi]
  · dsimp only [x] at fLo ⊢
    nlinarith only [fLo]

#print axioms phase_cotangent_height_envelope
end OpenMathResearch.LongCycleExcedances
