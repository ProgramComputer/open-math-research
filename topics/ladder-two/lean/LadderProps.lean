import LadderData
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial

namespace Ladder

private theorem row_estimates {W : ℕ → ℝ[X]} (h : Rows W) (n : ℕ) :
    (W n).natDegree ≤ n ∧ 0 < (W n).coeff n ∧ (W n).eval 0 = 1 ∧
      (W (n-1)).coeff (n-1) ≤ (W n).coeff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 6
    · have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [show (0 : ℕ)-1 = 0 by decide, show (1 : ℕ)-1 = 0 by decide,
          show (2 : ℕ)-1 = 1 by decide, show (3 : ℕ)-1 = 2 by decide,
          show (4 : ℕ)-1 = 3 by decide, show (5 : ℕ)-1 = 4 by decide,
          h.init0, h.init1, h.init2, h.init3, h.init4, h.init5] <;>
        refine ⟨?_, ?_, ?_, ?_⟩
      all_goals first
        | solve | compute_degree!
        | norm_num [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
            Polynomial.coeff_X_pow, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_natCast]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n-6, by omega⟩
      have d0 := (ih k (by omega)).1
      have d1 := (ih (k+1) (by omega)).1
      have d2 := (ih (k+2) (by omega)).1
      have d3 := (ih (k+3) (by omega)).1
      have d4 := (ih (k+4) (by omega)).1
      have d5 := (ih (k+5) (by omega)).1
      have p1 : (1 + 2*X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
      have p2 : (6*X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
      have p3 : (X*(1+7*X-X^2) : ℝ[X]).natDegree ≤ 3 := by compute_degree!
      have p4 : (X^2*(1+X) : ℝ[X]).natDegree ≤ 3 := by compute_degree!
      have p5 : (X^3*(X-1) : ℝ[X]).natDegree ≤ 4 := by compute_degree!
      have p6 : (X^4 : ℝ[X]).natDegree ≤ 4 := by compute_degree!
      have b1 := natDegree_mul_le_of_le p1 d5
      have b2 := natDegree_mul_le_of_le p2 d4
      have b3 := natDegree_mul_le_of_le p3 d3
      have b4 := natDegree_mul_le_of_le p4 d2
      have b5 := natDegree_mul_le_of_le p5 d1
      have b6 := natDegree_mul_le_of_le p6 d0
      have hcoeff (j : ℕ) (hj : k+6 ≤ j) :
          (W (k+6)).coeff j =
            ((1+2*X)*W (k+5)).coeff j + (X*(1+7*X-X^2)*W (k+3)).coeff j := by
        rw [h.recur]
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub]
        rw [coeff_eq_zero_of_natDegree_lt (b2.trans_lt (by omega : 1+(k+4) < j)),
          coeff_eq_zero_of_natDegree_lt (b4.trans_lt (by omega : 3+(k+2) < j)),
          coeff_eq_zero_of_natDegree_lt (b5.trans_lt (by omega : 4+(k+1) < j)),
          coeff_eq_zero_of_natDegree_lt (b6.trans_lt (by omega : 4+k < j))]
        simp
      have htop : (W (k+6)).coeff (k+6) =
          2*(W (k+5)).coeff (k+5) - (W (k+3)).coeff (k+3) := by
        rw [hcoeff _ le_rfl]
        have c1 := coeff_mul_add_eq_of_natDegree_le p1 d5
        have c3 := coeff_mul_add_eq_of_natDegree_le p3 d3
        rw [show 1+(k+5) = k+6 by omega] at c1
        rw [show 3+(k+3) = k+6 by omega] at c3
        have cp3 : (X*(1+7*X-X^2) : ℝ[X]).coeff 3 = -1 := by
          rw [show (X*(1+7*X-X^2) : ℝ[X]) = X + 7*X^2 - X^3 by ring]
          norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X,
            Polynomial.coeff_X_pow]
        rw [c1, c3, cp3]
        norm_num [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X] <;> ring
      have h45 := (ih (k+5) (by omega)).2.2.2
      have h34 := (ih (k+4) (by omega)).2.2.2
      rw [show k+5-1 = k+4 by omega] at h45
      rw [show k+4-1 = k+3 by omega] at h34
      have hpositive := (ih (k+5) (by omega)).2.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply natDegree_le_iff_coeff_eq_zero.mpr
        intro j hj
        rw [hcoeff j hj.le, coeff_eq_zero_of_natDegree_lt (b1.trans_lt (by omega)),
          coeff_eq_zero_of_natDegree_lt (b3.trans_lt (by omega)), add_zero]
      · rw [htop]
        linarith
      · rw [h.recur]
        simpa [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_natCast] using (ih (k+5) (by omega)).2.2.1
      · rw [show k+6-1 = k+5 by omega, htop]
        linarith

theorem props {W : ℕ → ℝ[X]} (h : Rows W) (n : ℕ) :
    (W n).natDegree = n ∧ 0 < (W n).leadingCoeff ∧ 0 < (W n).eval 0 := by
  obtain ⟨hd, hc, hz, _⟩ := row_estimates h n
  have hdegree := le_antisymm hd (le_natDegree_of_ne_zero hc.ne')
  refine ⟨hdegree, ?_, by simp [hz]⟩
  rw [← coeff_natDegree, hdegree]
  exact hc

#print axioms props

end Ladder
