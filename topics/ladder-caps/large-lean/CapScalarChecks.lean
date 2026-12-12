import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CapScalarChecks

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 100000


theorem minimum_1 : (50^20 * 10000000^56538 * 8005219^10 * 81994783^69016 * 177953047^18322 : ℕ) < (69^20 * 10664927^56538 * 10000000^10 * 80000000^69016 * 160000000^18322 : ℕ) := by decide
#print axioms minimum_1

theorem minimum_2 : (50^20 * 3000000^56538 * 100107^10 * 88998933^69016 * 240990397^18322 : ℕ) < (69^20 * 3899893^56538 * 1000000^10 * 80000000^69016 * 160000000^18322 : ℕ) := by decide
#print axioms minimum_2

private theorem prodPow_pos {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i j k : ℕ) :
    0 < a^i * b^j * c^k :=
  mul_pos (mul_pos (pow_pos ha i) (pow_pos hb j)) (pow_pos hc k)

private theorem pairPow_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i j : ℕ) :
    0 < a^i * b^j :=
  mul_pos (pow_pos ha i) (pow_pos hb j)

theorem minimum_1_real :
    (1 - (1994781/10000000 : ℝ))^10 *
      (1 + (1994783/10000000 : ℝ)/8)^69016 *
      (1 + 9*(1994783/10000000 : ℝ)/16)^18322 <
      (69/50 : ℝ)^20 * (1 + (1994781/10000000 : ℝ)/3)^56538 := by
  rw [show 1 - (1994781/10000000 : ℝ) = 8005219/10000000 by norm_num,
    show 1 + (1994783/10000000 : ℝ)/8 = 81994783/80000000 by norm_num,
    show 1 + 9*(1994783/10000000 : ℝ)/16 = 177953047/160000000 by norm_num,
    show 1 + (1994781/10000000 : ℝ)/3 = 10664927/10000000 by norm_num]
  simp only [div_pow, div_mul_div_comm]
  have hleft := prodPow_pos (show (0:ℝ) < 10000000 by norm_num)
    (show (0:ℝ) < 80000000 by norm_num) (show (0:ℝ) < 160000000 by norm_num) 10 69016 18322
  have hright := pairPow_pos (show (0:ℝ) < 50 by norm_num)
    (show (0:ℝ) < 10000000 by norm_num) 20 56538
  apply (div_lt_div_iff₀ hleft hright).mpr
  have h : (50^20 * 10000000^56538 * 8005219^10 * 81994783^69016 *
      177953047^18322 : ℝ) < (69^20 * 10664927^56538 *
        10000000^10 * 80000000^69016 * 160000000^18322 : ℝ) := by
    exact_mod_cast minimum_1
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

theorem minimum_2_real :
    (1 - (8998930/10000000 : ℝ))^10 *
      (1 + (8998933/10000000 : ℝ)/8)^69016 *
      (1 + 9*(8998933/10000000 : ℝ)/16)^18322 <
      (69/50 : ℝ)^20 * (1 + (8998930/10000000 : ℝ)/3)^56538 := by
  rw [show 1 - (8998930/10000000 : ℝ) = 100107/1000000 by norm_num,
    show 1 + (8998933/10000000 : ℝ)/8 = 88998933/80000000 by norm_num,
    show 1 + 9*(8998933/10000000 : ℝ)/16 = 240990397/160000000 by norm_num,
    show 1 + (8998930/10000000 : ℝ)/3 = 3899893/3000000 by norm_num]
  simp only [div_pow, div_mul_div_comm]
  have hleft := prodPow_pos (show (0:ℝ) < 1000000 by norm_num)
    (show (0:ℝ) < 80000000 by norm_num) (show (0:ℝ) < 160000000 by norm_num) 10 69016 18322
  have hright := pairPow_pos (show (0:ℝ) < 50 by norm_num)
    (show (0:ℝ) < 3000000 by norm_num) 20 56538
  apply (div_lt_div_iff₀ hleft hright).mpr
  have h : (50^20 * 3000000^56538 * 100107^10 * 88998933^69016 *
      240990397^18322 : ℝ) < (69^20 * 3899893^56538 *
        1000000^10 * 80000000^69016 * 160000000^18322 : ℝ) := by
    exact_mod_cast minimum_2
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

#print axioms minimum_1_real
#print axioms minimum_2_real

end CapScalarChecks
