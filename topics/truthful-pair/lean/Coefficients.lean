import FacilityRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.FieldSimp

/-! The target ratio and weights for two facilities. All counts are real
arguments of polynomial expressions, except the integral population n. -/
noncomputable section
namespace TwoFacility

def serialWeight (a c : ℝ) : ℝ := 4 * a * (a + 2 * c)

def pairWeight (n c : ℝ) : ℝ := 3 * c * (n + 4 * c + 4)

def mass (a b c : ℝ) : ℝ :=
  serialWeight a c + serialWeight b c + pairWeight (a + b + c) c

def singletonCol (a b c : ℝ) : ℝ :=
  4 * (a + 2 * c) * (a + b + 2 * c - 1) +
  serialWeight b c * ((a + c - 1) / (a + c))

def doubleCol (a b c : ℝ) : ℝ :=
  serialWeight b c * ((a + c - 1) / (a + c)) +
  (3 / 4) * (a + b + 5 * c + 4) * (4 * c - 4 + 3 * a + b)

lemma high_add_low (n : ℕ) : high n + low n = n := by
  unfold high low
  rw [← Nat.cast_add]
  exact congrArg (fun m : ℕ => (m : ℝ)) (by omega)

lemma high_low_sq (n : ℕ) : (high n - low n) ^ 2 ≤ 1 := by
  have h : (n + 1) / 2 = n / 2 ∨ (n + 1) / 2 = n / 2 + 1 := by omega
  unfold high low
  rcases h with h | h <;> rw [h] <;> norm_num

lemma high_low_pos {n : ℕ} (hn : 2 ≤ n) : 0 < high n ^ 2 + low n ^ 2 := by
  have h : 0 < n / 2 := by omega
  unfold high low
  positivity

lemma half_shortfall {n : ℕ} (hn : 2 ≤ n) :
    3 / 2 - halfFactor n ≤ (2 * (n : ℝ) + 1) / (n : ℝ) ^ 2 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs := high_low_pos hn
  have hsq : (high n + low n) ^ 2 = (n : ℝ) ^ 2 := by rw [high_add_low]
  have ht : (n : ℝ) ^ 2 ≤ 2 * (high n ^ 2 + low n ^ 2) := by
    nlinarith only [hsq, sq_nonneg (high n - low n)]
  calc
    3 / 2 - halfFactor n ≤ (2 * (n : ℝ) + 1) / (2 * (high n ^ 2 + low n ^ 2)) := by
      unfold halfFactor
      field_simp
      nlinarith only [high_low_sq n]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) ht

end TwoFacility
