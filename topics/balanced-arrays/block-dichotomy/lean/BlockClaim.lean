import BlockStatement
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Basic.Real.Basic

/-! Specification in terms of the labeled arrays. No asymptotic counting formula
or assumption about the location of the zeros is part of the hypotheses. -/
namespace Blocks
open Polynomial

noncomputable def poly (n d r L : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (top n d r + 1), C (count n d r L j : ℝ) * X^j

def FullStatement : Prop :=
  ∀ d r : ℕ, 0 < r → r ≤ d →
    (∀ n L : ℕ, 0 < L →
      (poly n d r L).natDegree = top n d r ∧
      (∀ k, (poly n d r L).coeff k = (count n d r L k : ℝ)) ∧
      (∀ k, 0 < count n d r L k ↔ k ≤ top n d r)) ∧
    (r ∣ d ↔ ∀ n : ℕ, ∃ W : ℕ, ∀ L ≥ W, (poly n d r L).Splits) ∧
    (r ∣ d → ∀ n B : ℕ, ∃ W : ℕ, ∀ L ≥ W,
      (∀ i : ℕ, i+2 ≤ top n d r →
        B * count n d r L i * count n d r L (i+2) < count n d r L (i+1)^2) ∧
      (∃ x : Fin (top n d r) → ℝ, StrictMono x ∧
        ∀ j, 0 < x j ∧ (poly n d r L).eval (-x j) = 0)) ∧
    (¬ r ∣ d → ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ i : ℕ, ∀ B : ℕ, ∃ W : ℕ, ∀ L ≥ W,
      ¬ (poly n d r L).Splits ∧
      ∀ h ≤ M, i+r*h+2 ≤ top n d r ∧
        B * count n d r L (i+r*h+1)^2 <
          count n d r L (i+r*h) * count n d r L (i+r*h+2))

end Blocks
