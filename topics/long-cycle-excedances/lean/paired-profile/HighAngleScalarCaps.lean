import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section

namespace OpenMathResearch.LongCycleExcedances
open Real

private theorem exp_le_eighth_power {x : ℝ} (hx : 0 ≤ x) (hx8 : x < 8) :
    Real.exp x ≤ (1/(1-x/8))^8 := by
  have hdiv : x/8 < 1 := by linarith
  have hnonneg : 0 ≤ x/8 := by positivity
  have he := exp_bound_div_one_sub_of_interval hnonneg hdiv
  calc
    exp x = (exp (x/8))^8 := by
      rw [←exp_nat_mul]
      congr 1
      push_cast
      ring
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le he 8

theorem high_angle_near_product_cap : exp (253/900:ℝ) ≤ 4/3 := by
  exact (exp_le_eighth_power (by norm_num : (0:ℝ) ≤ 253/900) (by norm_num)).trans (by norm_num)

theorem high_angle_all_product_cap : exp (1001/1800:ℝ) ≤ 9/5 := by
  exact (exp_le_eighth_power (by norm_num : (0:ℝ) ≤ 1001/1800) (by norm_num)).trans (by norm_num)

theorem high_angle_tilted_product_cap : exp (728/225:ℝ) ≤ 28 := by
  calc
    _ ≤ exp (13/4:ℝ) := exp_le_exp.mpr (by norm_num)
    _ = (exp 1)^3 * exp (1/4:ℝ) := by
      rw [show (13/4:ℝ)=3+1/4 by norm_num,exp_add,← exp_nat_mul]
      norm_num
    _ ≤ (11/4:ℝ)^3 * (4/3:ℝ) := by
      apply mul_le_mul
      · apply pow_le_pow_left₀ (exp_pos _).le
        exact exp_one_lt_d9.le.trans (by norm_num)
      · exact (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).trans (by norm_num)
      · exact (exp_pos _).le
      · positivity
    _ ≤ _ := by norm_num

theorem high_angle_atom_tail_cap : 28/(9/8:ℝ)^72 ≤ 1/160 := by norm_num

theorem high_angle_scalar_reserve :
    (1/20:ℝ) + 2/3 + 2*(13/5)*(9/5)/60 + (2/95+2/15+(9/5)/5/60) + (13/5)*(2+1/60)/160
       < 2*(547/1000) := by norm_num

#print axioms high_angle_near_product_cap
#print axioms high_angle_all_product_cap
#print axioms high_angle_tilted_product_cap
#print axioms high_angle_atom_tail_cap
#print axioms high_angle_scalar_reserve
end OpenMathResearch.LongCycleExcedances
