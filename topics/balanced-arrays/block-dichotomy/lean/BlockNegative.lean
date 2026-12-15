import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! A coefficient obstruction to real splitting, using only linear factors. -/

namespace Blocks

open Polynomial

/-- Strengthen adjacent log-concavity to the inequalities for every pair of indices.
This controls the mixed term after multiplying by a linear factor. -/
private def LogConcaveCoeffs (p : ℝ[X]) : Prop :=
  (∀ i, 0 ≤ p.coeff i) ∧
  ∀ i j : ℕ, i ≤ j → p.coeff i * p.coeff (j+1) ≤ p.coeff (i+1) * p.coeff j

private theorem linear_mul {p : ℝ[X]} (hp : LogConcaveCoeffs p) {a : ℝ} (ha : 0 ≤ a) :
    LogConcaveCoeffs ((X + C a) * p) := by
  obtain ⟨hn, hc⟩ := hp
  have shift (j : ℕ) : 0 ≤ (X * p).coeff j := by
    cases j with
    | zero => simp
    | succ j =>
      rw [coeff_X_mul]
      exact hn j
  rw [add_mul]
  constructor
  · intro j
    rw [coeff_add, coeff_C_mul]
    exact add_nonneg (shift j) (mul_nonneg ha (hn j))
  intro i j hij
  have high := mul_le_mul_of_nonneg_left (hc i j hij) (sq_nonneg a)
  simp only [coeff_add, coeff_X_mul, coeff_C_mul]
  cases i with
  | zero =>
    rw [coeff_X_mul_zero]
    linarith only [high, mul_nonneg (hn 0) (shift j),
      mul_nonneg (mul_nonneg ha (hn 1)) (shift j)]
  | succ i =>
    cases j with
    | zero => exact absurd hij (Nat.not_succ_le_zero i)
    | succ j =>
      rw [coeff_X_mul, coeff_X_mul]
      have h := Nat.le_of_succ_le_succ hij
      have mixed : p.coeff i * p.coeff (j+2) ≤ p.coeff (i+2) * p.coeff j := by
        rcases Nat.lt_or_eq_of_le h with hlt | rfl
        · exact (hc i (j+1) (Nat.le.step h)).trans (hc (i+1) j hlt)
        · exact le_of_eq (mul_comm _ _)
      linarith only [high, hc i j h, mul_le_mul_of_nonneg_left mixed ha]

private theorem prod_log_concave (s : Multiset ℝ) (hs : ∀ x ∈ s, x ≤ 0) :
    LogConcaveCoeffs (s.map (X - C ·)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    constructor
    · intro i
      rw [coeff_one]
      split <;> simp
    · intro i j _
      simp [coeff_one]
  | cons x s ih =>
    obtain ⟨hx, hs⟩ := Multiset.forall_mem_cons.mp hs
    rw [Multiset.map_cons, Multiset.prod_cons, sub_eq_add_neg, ← C_neg]
    exact linear_mul (ih hs) (neg_nonneg.mpr hx)

/-- A split polynomial with no positive roots has log-concave coefficients.
The leading coefficient can have either sign, since it enters squared. -/
private theorem coeff_log_concave {p : ℝ[X]} (hp : p.Splits)
    (h : ∀ x ∈ p.roots, x ≤ 0) (i : ℕ) :
    p.coeff i * p.coeff (i+2) ≤ p.coeff (i+1) ^ 2 := by
  have hc := (prod_log_concave p.roots h).2 i (i+1) (Nat.le_succ i)
  rw [hp.eq_prod_roots, coeff_C_mul, coeff_C_mul, coeff_C_mul]
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg p.leadingCoeff)]

/-- A strict failure of log-concavity rules out real splitting. -/
theorem not_split (a : ℕ → ℕ) (m i : ℕ) (ha : ∀ j ≤ m, 0 < a j) (hi : i+2 ≤ m)
    (hg : a (i+1)^2 < a i * a (i+2)) :
    ¬ (∑ j ∈ Finset.range (m+1), C (a j : ℝ) * X^j).Splits := by
  let p : ℝ[X] := ∑ j ∈ Finset.range (m+1), C (a j : ℝ) * X^j
  intro hp
  have h : ∀ x ∈ p.roots, x ≤ 0 := by
    intro x hx
    by_contra! hpos
    have pos : 0 < p.eval x := by
      unfold p
      simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      apply Finset.sum_pos'
      · exact fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpos.le j)
      · refine ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m), ?_⟩
        rw [pow_zero, mul_one]
        exact Nat.cast_pos.mpr (ha 0 (Nat.zero_le m))
    exact pos.ne' (isRoot_of_mem_roots hx)
  have coeff (j : ℕ) (hj : j ≤ m) : p.coeff j = a j := by
    unfold p
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem j
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
    · simp
    · intro k _ hk
      rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hk)]
  have hc := coeff_log_concave (p := p) hp h i
  rw [coeff i (Nat.le_of_succ_le (Nat.le_of_succ_le hi)), coeff (i+2) hi,
    coeff (i+1) (Nat.le_of_succ_le hi)] at hc
  exact (not_lt_of_ge hc) (by exact_mod_cast hg)

end Blocks
