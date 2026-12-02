import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real

/-- The binomial-transform boundary error stays below one millionth even
after multiplying by the rank. This bound holds for the old row and its successor. -/
theorem intermediate_transform_error {m p : ℕ} (hm : m ≤ 10001) (hp : 0 < p)
    (hP : p ≤ 50) (hs : 50*p ≤ m) :
    (p:ℝ)*(2*((m:ℝ)*(1-1/(p:ℝ))^m)) ≤ 1/1000000 := by
  have hpR : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have hmR : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have μ : (50:ℝ) ≤ (m:ℝ)/p := (le_div_iff₀ hpR).mpr (by exact_mod_cast hs)
  have arg : (m:ℝ)/p ≤ (m:ℝ) := (div_le_self (by positivity) h1)
  have step := one_sub_div_pow_le_exp_neg arg
  have ident : ((m:ℝ)/p)/m = 1/(p:ℝ) := by field_simp
  rw [ident] at step
  have small : exp (-((m:ℝ)/p)) ≤ 1/(2:ℝ)^50 := by
    rw [exp_neg,one_div]
    apply (inv_le_inv₀ (exp_pos _) (by positivity)).mpr
    calc
      (2:ℝ)^50 ≤ (exp 1)^50 := pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp (1:ℝ)]) _
      _ = exp (50:ℝ) := by rw [←exp_nat_mul]; norm_num
      _ ≤ _ := exp_le_exp.mpr μ
  have s0 : 0 ≤ (1 - 1/(p:ℝ))^m := pow_nonneg (sub_nonneg.mpr ((div_le_one hpR).mpr h1)) _
  have mh : (m:ℝ) ≤ 10001 := by exact_mod_cast hm
  have ph : (p:ℝ) ≤ 50 := by exact_mod_cast hP
  have inner := mul_le_mul mh (step.trans small) s0 (by norm_num : (0:ℝ) ≤ 10001)
  have total := mul_le_mul ph (mul_le_mul_of_nonneg_left inner (by norm_num : (0:ℝ) ≤ 2))
    (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg m) s0)) (by norm_num : (0:ℝ) ≤ 50)
  exact total.trans (by norm_num)

#print axioms intermediate_transform_error
end OpenMathResearch.LongCycleExcedances
