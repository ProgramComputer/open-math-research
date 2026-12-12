import OneRows
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas

namespace OneLadder
open Polynomial

private theorem two_eq_C : (2 : ℝ[X]) = C (2 : ℝ) :=
  (map_natCast (C : ℝ →+* ℝ[X]) 2).symm

private theorem four_eq_C : (4 : ℝ[X]) = C (4 : ℝ) :=
  (map_natCast (C : ℝ →+* ℝ[X]) 4).symm

private theorem coeff_rec (n k : ℕ) :
    (P (n + 3)).coeff (k + 3) =
      (P (n + 2)).coeff (k + 3) + 2 * (P (n + 2)).coeff (k + 2) +
        (P (n + 1)).coeff (k + 2) - (P n).coeff k := by
  rw [recP]
  simp only [add_mul, one_mul, coeff_sub, coeff_add]
  rw [two_eq_C, mul_assoc, coeff_C_mul]
  rw [show k + 3 = (k + 2) + 1 by omega, coeff_X_mul, coeff_X_mul]
  rw [coeff_X_pow_mul]

theorem coeff_above (n k : ℕ) (h : n < k) : (P n).coeff k = 0 := by
  induction n using Nat.strong_induction_on generalizing k
  rename_i n ih
  obtain _ | _ | _ | n := n
  · simp [p0, coeff_one, Nat.ne_of_gt h]
  · have h0 : k ≠ 0 := by omega
    have h1 : 1 ≠ k := by omega
    simp [p1, coeff_one, coeff_X, h0, h1]
  · have h0 : k ≠ 0 := by omega
    have h1 : 1 ≠ k := by omega
    have h2 : k ≠ 2 := by omega
    rw [p2, coeff_add, coeff_add]
    simp [four_eq_C, two_eq_C, coeff_one, coeff_X, coeff_X_pow, h0, h1, h2]
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 3 := ⟨k - 3, by omega⟩
    rw [coeff_rec]
    rw [ih (n + 2) (by omega) (j + 3) (by omega),
      ih (n + 2) (by omega) (j + 2) (by omega),
      ih (n + 1) (by omega) (j + 2) (by omega),
      ih n (by omega) j (by omega)]
    ring

theorem coeff_top (n : ℕ) : (P n).coeff n = (Nat.fib (n + 1) : ℝ) := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  obtain _ | _ | _ | n := n
  · simp [p0]
  · simp [p1, coeff_one]
  · rw [p2, coeff_add, coeff_add]
    norm_num [four_eq_C, two_eq_C, coeff_one, coeff_X, Nat.fib_add_two]
  · rw [coeff_rec, coeff_above (n + 2) (n + 3) (by omega),
      coeff_above (n + 1) (n + 2) (by omega), ih (n + 2) (by omega), ih n (by omega)]
    rw [show n + 3 + 1 = (n + 2) + 2 by omega, @Nat.fib_add_two (n + 2),
      show n + 2 + 1 = (n + 1) + 2 by omega, @Nat.fib_add_two (n + 1)]
    push_cast
    ring

theorem coeff_top_pos (n : ℕ) : 0 < (P n).coeff n := by
  rw [coeff_top]
  exact_mod_cast Nat.fib_pos.2 (Nat.zero_lt_succ n)

theorem natDegree_P (n : ℕ) : (P n).natDegree = n :=
  le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k h => coeff_above n k h)
    (le_natDegree_of_ne_zero (ne_of_gt (coeff_top_pos n)))

theorem degree_P (n : ℕ) : (P n).degree = (n : WithBot ℕ) := by
  have hn : P n ≠ 0 := fun h => by simpa [h] using coeff_top_pos n
  rw [degree_eq_natDegree hn, natDegree_P]

theorem leadingCoeff_P (n : ℕ) : (P n).leadingCoeff = (Nat.fib (n + 1) : ℝ) := by
  rw [leadingCoeff, natDegree_P, coeff_top]

theorem leadingCoeff_P_pos (n : ℕ) : 0 < (P n).leadingCoeff := by
  rw [leadingCoeff, natDegree_P]
  exact coeff_top_pos n

theorem coeff_zero_P (n : ℕ) : (P n).coeff 0 = 1 := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  obtain _ | _ | _ | n := n
  · simp [p0]
  · simp [p1]
  · rw [p2, coeff_add, coeff_add]
    norm_num [mul_coeff_zero]
  · rw [recP, coeff_sub, coeff_add]
    simp [mul_coeff_zero, ih (n + 2) (by omega)]

theorem eval_zero_P (n : ℕ) : (P n).eval 0 = 1 := by
  simpa only [coeff_zero_eq_eval_zero] using coeff_zero_P n

end OneLadder
