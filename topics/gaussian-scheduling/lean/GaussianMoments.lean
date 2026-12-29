import GaussianClaim
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact Lebesgue integrals on the interval from -1/4 to 1/4. -/

open MeasureTheory

namespace Sensor

lemma second : (∫ x in Set.Icc (-(1 / 4 : ℝ)) (1 / 4), x ^ 2) = 1 / 96 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 4 : ℝ) ≤ 1 / 4), integral_pow 2]
  norm_num

lemma centered :
    (∫ x in Set.Icc (-(1 / 4 : ℝ)) (1 / 4), (|x| - 1 / 8) ^ 2) = 1 / 384 := by
  -- On the right half, translate the midpoint to zero.
  have right : (∫ x in (0 : ℝ)..(1 / 4), (|x| - 1 / 8) ^ 2) = 1 / 768 := by
    calc
      _ = ∫ x in (0 : ℝ)..(1 / 4), (x - 1 / 8) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hx
        simp only [abs_of_nonneg hx.1]
      _ = ∫ x in (0 - 1 / 8 : ℝ)..(1 / 4 - 1 / 8), x ^ 2 :=
        intervalIntegral.integral_comp_sub_right (a := 0) (b := 1 / 4) (fun x : ℝ => x ^ 2) (1 / 8)
      _ = 1 / 768 := by
        rw [integral_pow 2]
        norm_num
  -- Reflection identifies the two halves, including their endpoint at zero.
  have reflect : (∫ x in (0 : ℝ)..(1 / 4), (|x| - 1 / 8) ^ 2) =
      ∫ x in (-(1 / 4 : ℝ))..0, (|x| - 1 / 8) ^ 2 := by
    simpa only [abs_neg, neg_zero] using
      intervalIntegral.integral_comp_neg (a := 0) (b := 1 / 4) (fun x : ℝ => (|x| - 1 / 8) ^ 2)
  have hf : Continuous (fun x : ℝ => (|x| - 1 / 8) ^ 2) :=
    (continuous_abs.sub continuous_const).pow 2
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 4 : ℝ) ≤ 1 / 4),
    ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable (-(1 / 4)) 0) (hf.intervalIntegrable 0 (1 / 4)),
    ← reflect, right]
  norm_num

lemma length : (∫ _x in Set.Icc (-(1 / 4 : ℝ)) (1 / 4), (1 : ℝ)) = 1 / 2 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 4 : ℝ) ≤ 1 / 4), integral_one]
  norm_num

end Sensor
