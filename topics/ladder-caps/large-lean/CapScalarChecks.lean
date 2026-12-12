import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CapScalarChecks

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000


set_option exponentiation.threshold 100000 in
theorem minimum_1 : (50^20 * 10000000^56538 * 8005219^10 * 81994783^69016 * 177953047^18322 : ℕ) < (69^20 * 10664927^56538 * 10000000^10 * 80000000^69016 * 160000000^18322 : ℕ) := by decide
#print axioms minimum_1

set_option exponentiation.threshold 100000 in
theorem minimum_2 : (50^20 * 3000000^56538 * 100107^10 * 88998933^69016 * 240990397^18322 : ℕ) < (69^20 * 3899893^56538 * 1000000^10 * 80000000^69016 * 160000000^18322 : ℕ) := by decide
#print axioms minimum_2

-- Retain the exact exponents while keeping real powers opaque to unification.
private opaque middleExponent : {n : ℕ // n = 69016} := ⟨69016, rfl⟩
private opaque lastExponent : {n : ℕ // n = 18322} := ⟨18322, rfl⟩
private opaque rightExponent : {n : ℕ // n = 56538} := ⟨56538, rfl⟩

private theorem cross_pow_products (a b c d e f g h i j n1 n2 n3 n4 n5 : ℕ)
    (hb : 0 < b) (hd : 0 < d) (hf : 0 < f) (hh : 0 < h) (hj : 0 < j)
    (cross : h^n4 * j^n5 * a^n1 * c^n2 * e^n3 < g^n4 * i^n5 * b^n1 * d^n2 * f^n3) :
    ((a:ℝ)/b)^n1 * ((c:ℝ)/d)^n2 * ((e:ℝ)/f)^n3 <
      ((g:ℝ)/h)^n4 * ((i:ℝ)/j)^n5 := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hf' : (0:ℝ) < f := by exact_mod_cast hf
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  simp only [div_pow, div_mul_div_comm]
  apply (div_lt_div_iff₀
    (mul_pos (mul_pos (pow_pos hb' n1) (pow_pos hd' n2)) (pow_pos hf' n3))
    (mul_pos (pow_pos hh' n4) (pow_pos hj' n5))).mpr
  have cross' : (h:ℝ)^n4 * j^n5 * a^n1 * c^n2 * e^n3 <
      (g:ℝ)^n4 * i^n5 * b^n1 * d^n2 * f^n3 := by exact_mod_cast cross
  simpa only [mul_assoc, mul_comm, mul_left_comm] using cross'

theorem minimum_1_real :
    (1 - (1994781/10000000 : ℝ))^10 *
      (1 + (1994783/10000000 : ℝ)/8)^69016 *
      (1 + 9*(1994783/10000000 : ℝ)/16)^18322 <
      (69/50 : ℝ)^20 * (1 + (1994781/10000000 : ℝ)/3)^56538 := by
  rw [show 1 - (1994781/10000000 : ℝ) = 8005219/10000000 by norm_num,
    show 1 + (1994783/10000000 : ℝ)/8 = 81994783/80000000 by norm_num,
    show 1 + 9*(1994783/10000000 : ℝ)/16 = 177953047/160000000 by norm_num,
    show 1 + (1994781/10000000 : ℝ)/3 = 10664927/10000000 by norm_num]
  rw [← middleExponent.property, ← lastExponent.property, ← rightExponent.property]
  simpa only [Nat.cast_ofNat] using cross_pow_products 8005219 10000000 81994783 80000000
    177953047 160000000 69 50 10664927 10000000 10 middleExponent.val lastExponent.val 20 rightExponent.val
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [middleExponent.property, lastExponent.property, rightExponent.property] using minimum_1)

theorem minimum_2_real :
    (1 - (8998930/10000000 : ℝ))^10 *
      (1 + (8998933/10000000 : ℝ)/8)^69016 *
      (1 + 9*(8998933/10000000 : ℝ)/16)^18322 <
      (69/50 : ℝ)^20 * (1 + (8998930/10000000 : ℝ)/3)^56538 := by
  rw [show 1 - (8998930/10000000 : ℝ) = 100107/1000000 by norm_num,
    show 1 + (8998933/10000000 : ℝ)/8 = 88998933/80000000 by norm_num,
    show 1 + 9*(8998933/10000000 : ℝ)/16 = 240990397/160000000 by norm_num,
    show 1 + (8998930/10000000 : ℝ)/3 = 3899893/3000000 by norm_num]
  rw [← middleExponent.property, ← lastExponent.property, ← rightExponent.property]
  simpa only [Nat.cast_ofNat] using cross_pow_products 100107 1000000 88998933 80000000
    240990397 160000000 69 50 3899893 3000000 10 middleExponent.val lastExponent.val 20 rightExponent.val
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [middleExponent.property, lastExponent.property, rightExponent.property] using minimum_2)

#print axioms minimum_1_real
#print axioms minimum_2_real

end CapScalarChecks
