import MachineModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace Extra

def bins (i : ℕ) := 32768 * size i ^ 8

theorem size_pos (i : ℕ) : 0 < size i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih => rw [size]; positivity

theorem size_grow (i : ℕ) : 2 * size i ≤ size (i+1) := by
  have h := size_pos i
  have h' : size i ≤ size i ^ 5 := Nat.le_self_pow (by decide) _
  rw [size]
  omega

theorem size_mono {i j : ℕ} (h : i ≤ j) : size i ≤ size j := by
  induction h with
  | refl => exact le_rfl
  | @step j _ ih => exact le_trans ih (by change size j ≤ size (j+1); have := size_grow j; omega)

theorem dur_pos {a : ℕ} (ha : 0 < a) : 0 < dur a := by
  unfold dur
  positivity

theorem dur_le {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : dur b ≤ dur a := by
  unfold dur
  have e : (a : ℝ) ≤ b := by exact_mod_cast h
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [(show (0:ℝ) ≤ a by positivity)])

theorem shrink (i : ℕ) : 4 * dur (size (i+1)) ≤ dur (size i) := by
  have h := dur_le (by have := size_pos i; omega) (size_grow i)
  have hp : (0 : ℝ) < size i := by exact_mod_cast size_pos i
  have e : 4 * dur (2 * size i) = dur (size i) := by
    unfold dur
    push_cast
    field_simp
    ring
  linarith

theorem slot_area (i : ℕ) :
    (bins i : ℝ) * dur (size (i+1)) = dur (size i) / 2 := by
  have hp : (0 : ℝ) < size i := by exact_mod_cast size_pos i
  unfold bins dur
  rw [size]
  push_cast
  field_simp
  ring

theorem delay_cost (i : ℕ) :
    (size (i+1) : ℝ) * (dur (size i) / 8) * (dur (size i) / 2) = 16 * size i := by
  have hp : (0 : ℝ) < size i := by exact_mod_cast size_pos i
  unfold dur
  rw [size]
  push_cast
  field_simp
  ring

end Extra
end
