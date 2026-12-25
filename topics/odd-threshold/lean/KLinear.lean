import KBase

open Polynomial
noncomputable section
namespace Threshold

lemma T_sub (r : ℝ) (q p : ℝ[X]) : T r (q-p) = T r q - T r p := by
  simp only [T, map_sub]; ring

lemma T_const_mul (r a : ℝ) (q : ℝ[X]) : T r (C a * q) = C a * T r q := by
  rw [C_mul', T_smul, C_mul']

lemma T_linear (r a : ℝ) (q : ℝ[X]) :
    T r ((X - C a) * q) = (X - C a) * T r q - C r⁻¹ * q := by
  simp only [T, derivative_mul, map_sub, derivative_X, derivative_C]; ring

lemma iter_linear (r a : ℝ) (j : ℕ) (q : ℝ[X]) :
    (T r)^[j+1] ((X - C a) * q) = (X - C a) * (T r)^[j+1] q -
      C (((j:ℝ)+1) * r⁻¹) * (T r)^[j] q := by
  induction j with
  | zero => simp [T_linear]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, T_sub, T_const_mul, T_linear,
      ← Function.iterate_succ_apply' (T r) (j+1) q, ← Function.iterate_succ_apply' (T r) j q]
    simp only [Nat.cast_succ, map_mul, map_add, map_one]
    simp only [Nat.succ_eq_add_one]
    ring

lemma cell_linear (r a : ℝ) (i j : ℕ) (q : ℝ[X]) :
    cell r i (j+1) ((X - C a) * q) = ((i:ℝ) - a) * cell r i (j+1) q -
      ((j:ℝ)+1) * r⁻¹ * cell r i j q := by
  simp only [cell, iter_linear, eval_sub, eval_mul, eval_C, eval_X]

end Threshold
