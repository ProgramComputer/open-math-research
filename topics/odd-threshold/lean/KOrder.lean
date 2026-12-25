import KQuestion
import KBase
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

/-!
# LP 1 and polynomial moments

Ketcheson's rows use the displacement `k - i` from the start of the history.
The test polynomial for row `q` is therefore `(k - X)^q`. Applying one more
stage to this polynomial gives a recurrence for the row entries. We first
derive the same recurrence from (4.13c), then extend the row identities by
linearity. The substitution `X ↦ k - X` is its own inverse.
-/

noncomputable section

namespace Threshold
open Polynomial Finset

/-- The forward difference of the falling factorial of order `l+1`. -/
private lemma falling_diff (j l : ℕ) :
    (∏ t ∈ range (l + 1), (((j + 1 : ℕ) : ℝ) - t)) -
        (∏ t ∈ range (l + 1), ((j : ℝ) - t)) =
      ((l + 1 : ℕ) : ℝ) * ∏ t ∈ range l, ((j : ℝ) - t) := by
  rw [prod_range_succ', prod_range_succ]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_sub_add_right_eq_sub]
  ring

/-- Increasing `j` changes row `q+1` by a multiple of row `q`. -/
private lemma orderEntry_step (k i j q : ℕ) (r : ℝ) :
    orderEntry k i (j + 1) (q + 1) r - orderEntry k i j (q + 1) r =
      ((q + 1 : ℕ) : ℝ) / r * orderEntry k i j q r := by
  unfold orderEntry
  rw [← sum_sub_distrib, sum_range_succ', mul_sum]
  simp only [range_zero, prod_empty, sub_self, add_zero]
  refine sum_congr rfl fun l _ => ?_
  rw [← mul_sub, falling_diff, Nat.add_sub_add_right, pow_succ r]
  have h : ((q + 1 : ℕ) : ℝ) * (q.choose l : ℝ) =
      ((q + 1).choose (l + 1) : ℝ) * ((l + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq q l
  rw [div_eq_mul_inv, mul_inv]
  calc
    _ = (((q + 1).choose (l + 1) : ℝ) * ((l + 1 : ℕ) : ℝ)) *
        (((k : ℝ) - i) ^ (q - l) / (r ^ l) / r *
          ∏ t ∈ range l, ((j : ℝ) - t)) := by ring
    _ = _ := by rw [← h]; ring

private lemma orderEntry_initial (k i q : ℕ) (r : ℝ) :
    orderEntry k i 0 q r = ((k : ℝ) - i) ^ q := by
  unfold orderEntry
  rw [sum_range_succ']
  simp [prod_range_succ']

private lemma orderEntry_zero (k i j : ℕ) (r : ℝ) :
    orderEntry k i j 0 r = 1 := by
  simp [orderEntry]

/-- The degree bound is preserved by reflection in the interval endpoints. -/
private lemma reflected_degree (k : ℕ) :
    (C (k : ℝ) - X).natDegree ≤ 1 := by
  exact (natDegree_sub_le _ _).trans (by simp)

/-- The reflected powers span the same degree filtration as the monomials. -/
private lemma reflected_expansion (k p : ℕ) (f : ℝ[X]) (hf : f.natDegree ≤ p) :
    f = ∑ q ∈ range (p + 1), C ((f.comp (C (k : ℝ) - X)).coeff q) *
      (C (k : ℝ) - X) ^ q := by
  have hdeg : (f.comp (C (k : ℝ) - X)).natDegree < p + 1 := by
    rw [natDegree_comp]
    exact Nat.lt_succ_of_le ((Nat.mul_le_mul hf (reflected_degree k)).trans (by simp))
  have h := congrArg (fun g : ℝ[X] => g.comp (C (k : ℝ) - X))
    ((f.comp (C (k : ℝ) - X)).as_sum_range_C_mul_X_pow' hdeg)
  simpa only [comp_assoc, sub_comp, C_comp, X_comp, sub_sub_cancel, comp_X,
    Polynomial.sum_comp, mul_comp, pow_comp] using h

private lemma T_reflected_pow (k q : ℕ) (r : ℝ) :
    T r ((C (k : ℝ) - X) ^ (q + 1)) = (C (k : ℝ) - X) ^ (q + 1) +
      (((q + 1 : ℕ) : ℝ) / r) • (C (k : ℝ) - X) ^ q := by
  rw [T, derivative_pow_succ, derivative_sub, derivative_C, derivative_X,
    smul_eq_C_mul, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, map_mul]
  ring

/-- The order matrix in (4.13c) is the matrix of stage evaluations on the
reflected powers. This identity also covers row zero. -/
lemma cell_reflected_pow (k i j q : ℕ) (r : ℝ) :
    cell r i j ((C (k : ℝ) - X) ^ q) = orderEntry k i j q r := by
  induction j generalizing q with
  | zero => rw [cell_zero_stage, eval_pow, eval_sub, eval_C, eval_X, orderEntry_initial]
  | succ j ih =>
    rw [show ∀ f : ℝ[X], cell r i (j + 1) f = cell r i j (T r f) from
      fun f => by rw [cell, Function.iterate_succ_apply]; rfl]
    cases q with
    | zero =>
      rw [pow_zero, show T r 1 = 1 by simp [T], ← pow_zero (C (k : ℝ) - X), ih,
        orderEntry_zero, orderEntry_zero]
    | succ q =>
      rw [T_reflected_pow, cell_add, cell_smul, ih, ih]
      exact (sub_eq_iff_eq_add'.mp (orderEntry_step k i j q r)).symm

private lemma cell_C_mul (r : ℝ) (i j : ℕ) (a : ℝ) (f : ℝ[X]) :
    cell r i j (C a * f) = a * cell r i j f := by
  rw [← smul_eq_C_mul, cell_smul]

/-- The same nonnegative weights work in LP 1 and in the polynomial formulation.
The argument is algebraic. The source considers the LP only for positive radii. -/
theorem lp_iff_feasible {s k p : ℕ} {r : ℝ} (_hr : 0 < r) :
    LP s k p r ↔ Feasible s k p r := by
  constructor
  · rintro ⟨γ, hγ, h1, h⟩
    have rows : ∀ q : ℕ, q ≤ p →
        ∑ a, γ a * orderEntry k (a.1.val + 1) a.2.val q r = (k : ℝ) ^ q := by
      intro q hq
      cases q with
      | zero => simpa only [orderEntry_zero, mul_one, pow_zero] using h1
      | succ q => exact h _ (Nat.succ_pos q) hq
    refine ⟨γ, hγ, h1, ?_⟩
    intro f hf
    rw [reflected_expansion k p f hf]
    simp only [cell_sum, cell_C_mul, cell_reflected_pow, mul_sum,
      eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_C, eval_X, sub_zero]
    rw [sum_comm]
    refine sum_congr rfl fun q hq => ?_
    rw [← rows q (Nat.le_of_lt_succ (mem_range.mp hq)), mul_sum]
    exact sum_congr rfl fun a _ => mul_left_comm _ _ _
  · rintro ⟨γ, hγ, h1, h⟩
    refine ⟨γ, hγ, h1, ?_⟩
    intro q _ hq
    have hdeg : ((C (k : ℝ) - X) ^ q).natDegree ≤ p := by
      rw [natDegree_pow]
      exact (Nat.mul_le_mul hq (reflected_degree k)).trans (by simp)
    simpa only [cell_reflected_pow, eval_pow, eval_sub, eval_C, eval_X, sub_zero] using h _ hdeg

end Threshold
