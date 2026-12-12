import LadderMarkTransfer
import Mathlib.Algebra.Polynomial.Derivative

namespace LadderMark

open Polynomial

def rowC {R : Type*} [CommSemiring R] (t : R) : ℕ → Stage → ℕ → R
  | 0, dst, k => ((startWeights dst).map fun w =>
      if k = w.1 then t ^ w.2 else 0).sum
  | n + 1, dst, k => (stages.map fun src =>
      ((stepWeights src dst).map fun w =>
        if w.1 ≤ k then t ^ w.2 * rowC t n src (k - w.1) else 0).sum).sum

def markedC {R : Type*} [CommSemiring R] (t : R) (n k : ℕ) : R :=
  (stages.map fun s =>
    ((finishWeights s).map fun w => t ^ w.2 * rowC t n s k).sum).sum

private theorem coeff_list_sum {R : Type*} [Semiring R] (L : List R[X]) (k : ℕ) :
    L.sum.coeff k = (L.map fun p => p.coeff k).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp [coeff_add, ih]

private theorem coeff_weight {R : Type*} [CommSemiring R]
    (t : R) (p : R[X]) (w : Weight) (k : ℕ) :
    (C (t ^ w.2) * X ^ w.1 * p).coeff k =
      if w.1 ≤ k then t ^ w.2 * p.coeff (k - w.1) else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split <;> simp_all

theorem coeff_rowU {R : Type*} [CommSemiring R] (t : R) (n : ℕ) (dst : Stage) (k : ℕ) :
    (rowU t n dst).coeff k = rowC t n dst k := by
  induction n generalizing dst k with
  | zero =>
    simp only [rowU, rowC, coeff_list_sum, List.map_map, Function.comp_def,
      coeff_C_mul_X_pow]
  | succ n ih =>
    simp only [rowU, rowC, coeff_list_sum, List.map_map, Function.comp_def, coeff_weight, ih]

theorem coeff_markedU {R : Type*} [CommSemiring R] (t : R) (n k : ℕ) :
    (markedU t n).coeff k = markedC t n k := by
  simp only [markedU, markedC, coeff_list_sum, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  rw [coeff_weight, finish_red_eq s hw, if_pos (Nat.zero_le k), Nat.sub_zero, coeff_rowU]

end LadderMark
