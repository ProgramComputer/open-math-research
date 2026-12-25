import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open Polynomial
namespace Threshold

def T (r : ℝ) (q : ℝ[X]) := q - C r⁻¹ * derivative q

def cell (r : ℝ) (i j : ℕ) (q : ℝ[X]) : ℝ := ((T r)^[j] q).eval (i:ℝ)

def Feasible (s k p : ℕ) (r : ℝ) : Prop :=
  ∃ w : Fin k × Fin (s+1) → ℝ, (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = 1 ∧
    ∀ q : ℝ[X], q.natDegree ≤ p → ∑ a, w a * cell r (a.1.val+1) a.2.val q = q.eval 0

def Weak (s : ℕ) (r : ℝ) (q : ℝ[X]) : Prop :=
  q.eval 0 = 0 ∧ ∀ i : ℕ, 1 ≤ i → ∀ j : ℕ, j ≤ s → 0 ≤ cell r i j q

@[simp] lemma cell_zero_stage (r : ℝ) (i : ℕ) (q : ℝ[X]) :
    cell r i 0 q = q.eval (i:ℝ) := rfl

lemma T_add (r : ℝ) (q p : ℝ[X]) : T r (q+p) = T r q + T r p := by
  simp only [T, map_add]; ring

lemma T_smul (r : ℝ) (a : ℝ) (q : ℝ[X]) : T r (a • q) = a • T r q := by
  simp only [T, map_smul, smul_sub, mul_smul_comm]

lemma iter_smul (r : ℝ) (j : ℕ) (a : ℝ) (q : ℝ[X]) :
    (T r)^[j] (a • q) = a • (T r)^[j] q := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, T_smul, Function.iterate_succ_apply']

lemma iter_add (r : ℝ) (j : ℕ) (q p : ℝ[X]) :
    (T r)^[j] (q+p) = (T r)^[j] q + (T r)^[j] p := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply', ih, T_add]

lemma cell_add (r : ℝ) (i j : ℕ) (q p : ℝ[X]) :
    cell r i j (q+p) = cell r i j q + cell r i j p := by
  simp only [cell, iter_add, eval_add]

lemma cell_smul (r : ℝ) (i j : ℕ) (a : ℝ) (q : ℝ[X]) :
    cell r i j (a • q) = a * cell r i j q := by
  rw [cell, cell, iter_smul, ← C_mul', eval_mul, eval_C]

lemma cell_sum (r : ℝ) (i j : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    cell r i j (∑ a ∈ s, f a) = ∑ a ∈ s, cell r i j (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cell_smul r i j 0 (0:ℝ[X])
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cell_add, ih]

end Threshold
