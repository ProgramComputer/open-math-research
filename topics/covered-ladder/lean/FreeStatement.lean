import SixGraph
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CoveredStatement
open Polynomial
open scoped Classical

/-- Sum over all unordered families of disjoint connected edge sets. -/
noncomputable def count (n : ℕ) : ℝ[X] :=
  ∑ p ∈ (Six.grid n).powerset.powerset.filter Six.Valid, X ^ p.card

def claim : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ (r : Fin n → ℝ) (s : Fin (n+1) → ℝ),
      (count n).natDegree = n ∧ (count (n+1)).natDegree = n+1 ∧
      StrictAnti r ∧ StrictAnti s ∧ (∀ i, r i < 0) ∧ (∀ i, s i < 0) ∧
      (count n).roots = (Finset.univ.image r).val ∧
      (count (n+1)).roots = (Finset.univ.image s).val ∧
      ∀ i : Fin n, s i.succ < r i ∧ r i < s i.castSucc
end CoveredStatement
