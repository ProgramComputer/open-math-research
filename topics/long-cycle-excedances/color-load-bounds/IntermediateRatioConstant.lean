import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
namespace OpenMathResearch.LongCycleExcedances

/-- An upper envelope at p and a lower envelope at q bound the ratio even
when p is much smaller than q. The multiplier t can be max(1,q/p). -/
theorem intermediate_coefficient_ratio_bound {A B x y t : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (ht : 1 ≤ t) (hA1 : A ≤ 1)
    (hAx : A*x ≤ 151/100) (hy : y ≤ x*t)
    (hBy : 99/100 ≤ B*(1+(8/3:ℝ)*y)) :
    A/B ≤ (128/25:ℝ)*t := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have c := mul_le_mul_of_nonneg_left hy hA
  have d := mul_le_mul_of_nonneg_right hAx ht0
  have ncap : A*(1+(8/3:ℝ)*y) ≤ (1+(8/3:ℝ)*(151/100))*t := by
    linarith only [c,d,hA1,ht]
  by_contra! bad
  have rhs := (lt_div_iff₀ hB).mp bad
  have hD : 0 < 1+(8/3:ℝ)*y :=
    pos_of_mul_pos_right ((by norm_num : (0:ℝ)<99/100).trans_le hBy) hB.le
  have ss := mul_lt_mul_of_pos_right rhs hD
  have sB := mul_le_mul_of_nonneg_left hBy (show 0 ≤ (128/25:ℝ)*t by positivity)
  linarith only [ss,sB,ncap,ht]

#print axioms intermediate_coefficient_ratio_bound
end OpenMathResearch.LongCycleExcedances
