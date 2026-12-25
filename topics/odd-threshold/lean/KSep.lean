import KBase
import KSepGeometry
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Polynomial separators for the lag and stage constraints

The constant moment fixes the sum of the weights. The remaining moments
give one coordinate for each of X through X^p. We first find a normalized
vector of coefficients, then interpret it as a polynomial.
-/

noncomputable section
open Polynomial
namespace Threshold

private def moment (r : ℝ) (p i j : ℕ) (m : Fin p) : ℝ :=
  cell r i j (X ^ (m.val + 1))

private def separatorPoly {p : ℕ} (x : Fin p → ℝ) : ℝ[X] :=
  ∑ m, x m • (X ^ (m.val + 1) : ℝ[X])

private lemma separatorPoly_degree {p : ℕ} (x : Fin p → ℝ) :
    (separatorPoly x).natDegree ≤ p := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [separatorPoly, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro m _
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_smul_le _ _).trans_lt
    (by rw [natDegree_X_pow]; exact lt_of_le_of_lt m.isLt hn))

private lemma separatorPoly_zero {p : ℕ} (x : Fin p → ℝ) :
    (separatorPoly x).eval 0 = 0 := by
  simp [separatorPoly, eval_finsetSum, ← C_mul']

private lemma separatorPoly_coeff {p : ℕ} (x : Fin p → ℝ) (m : Fin p) :
    (separatorPoly x).coeff (m.val + 1) = x m := by
  simp [separatorPoly, ← C_mul', coeff_X_pow, Fin.val_inj]

private lemma separatorPoly_ne_zero {p : ℕ} {x : Fin p → ℝ} (hx : (∑ m, |x m|) = 1) :
    separatorPoly x ≠ 0 := by
  intro he
  have hzero (m : Fin p) : x m = 0 := by rw [← separatorPoly_coeff x m, he, coeff_zero]
  simp [hzero] at hx

private lemma cell_separatorPoly (r : ℝ) (i j : ℕ) {p : ℕ} (x : Fin p → ℝ) :
    cell r i j (separatorPoly x) = ∑ m, x m * moment r p i j m := by
  simp only [separatorPoly, cell_sum, cell_smul, moment]

private lemma cell_constant (r : ℝ) (i j : ℕ) (c : ℝ) : cell r i j (C c) = c := by
  have h : (T r)^[j] (C c) = C c := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih]; simp [T]
  rw [cell, h, eval_C]

private lemma split_constant {p : ℕ} (q : ℝ[X]) (hq : q.natDegree ≤ p) :
    q = separatorPoly (fun m : Fin p => q.coeff (m.val + 1)) + C (q.eval 0) := by
  calc
    _ = ∑ i ∈ Finset.range (p + 1), C (q.coeff i) * X ^ i :=
      q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq)
    _ = _ := by
      rw [Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range]
      simp only [separatorPoly, pow_zero, mul_one, coeff_zero_eq_eval_zero, C_mul']

/-- The positive-degree moments suffice once the sum of weights is one. -/
private lemma feasible_of_moments {s k p : ℕ} {r : ℝ}
    (w : Fin k × Fin (s+1) → ℝ) (hw : ∀ a, 0 ≤ w a) (hsum : (∑ a, w a) = 1)
    (hm : ∀ m, (∑ a, w a * moment r p (a.1.val+1) a.2.val m) = 0) :
    Feasible s k p r := by
  refine ⟨w, hw, hsum, fun q hq => ?_⟩
  let x (m : Fin p) := q.coeff (m.val + 1)
  have hv (i j : ℕ) : cell r i j q = (∑ m, x m * moment r p i j m) + q.eval 0 := by
    conv_lhs => rw [split_constant q hq]
    rw [cell_add, cell_separatorPoly, cell_constant]
  simp only [hv, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
  suffices (∑ a, w a * ∑ m, x m * moment r p (a.1.val+1) a.2.val m) = 0 by
    rw [this, zero_add]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun m _ => by simp_rw [mul_left_comm (w _) (x m), ← Finset.mul_sum, hm, mul_zero]

private theorem strict_coefficients {s k p : ℕ} {r : ℝ}
    (hk : 1 ≤ k) (h : ¬ Feasible s k p r) :
    ∃ x : Fin p → ℝ, (∑ m, |x m|) = 1 ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j ≤ s → 0 < ∑ m, x m * moment r p i j m := by
  let a₀ : Fin k × Fin (s+1) := (⟨0, hk⟩, 0)
  let v (a : Fin k × Fin (s+1)) := moment r p (a.1.val+1) a.2.val
  have hsep : ¬ ∃ w : Fin k × Fin (s+1) → ℝ, (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = 1 ∧
      ∀ m, (∑ a, w a * v a m) = 0 := by
    rintro ⟨w, hw, hsum, hm⟩
    exact h (feasible_of_moments w hw hsum hm)
  obtain ⟨x, hx, hv⟩ := finite_separator a₀ v hsep
  refine ⟨x, hx, fun i hi hik j hj => ?_⟩
  cases i with
  | zero => exact (Nat.not_succ_le_zero 0 hi).elim
  | succ i => exact hv (⟨i, hik⟩, ⟨j, Nat.lt_succ_of_le hj⟩)

/-- Infeasibility on the first k lags yields a polynomial strictly positive
at every tested lag and stage, with zero constant term. -/
theorem strict_separator {s k p : ℕ} {r : ℝ} (hk : 1 ≤ k) (h : ¬ Feasible s k p r) :
    ∃ q : ℝ[X], q.natDegree ≤ p ∧ q.eval 0 = 0 ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j ≤ s → 0 < cell r i j q := by
  obtain ⟨x, _, hv⟩ := strict_coefficients hk h
  refine ⟨separatorPoly x, separatorPoly_degree x, separatorPoly_zero x, fun i hi hik j hj => ?_⟩
  rw [cell_separatorPoly]
  exact hv i hi hik j hj

/-- Infeasibility at every finite history yields a single nonzero polynomial
satisfying all the weak inequalities. -/
theorem weak_separator {s p : ℕ} {r : ℝ} (h : ∀ k, ¬ Feasible s k p r) :
    ∃ q : ℝ[X], q ≠ 0 ∧ q.natDegree ≤ p ∧ q.eval 0 = 0 ∧
      ∀ i : ℕ, 1 ≤ i → ∀ j : ℕ, j ≤ s → 0 ≤ cell r i j q := by
  obtain ⟨x, hx, hv⟩ := all_lags_separator s (moment r p)
    (fun k hk => strict_coefficients hk (h k))
  refine ⟨separatorPoly x, separatorPoly_ne_zero hx, separatorPoly_degree x,
    separatorPoly_zero x, fun i hi j hj => ?_⟩
  rw [cell_separatorPoly]
  exact hv i hi j hj

end Threshold
