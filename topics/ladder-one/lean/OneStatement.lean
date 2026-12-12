import SixGraph
import Mathlib.Algebra.Polynomial.Roots

namespace CapOneStatement
open Polynomial
open scoped Classical

/-- A matching is an edge subset in which distinct edges have no common endpoint. -/
def IsMatching (m : Finset Six.Edge) : Prop :=
  ∀ e ∈ m, ∀ f ∈ m, e ≠ f →
    ∀ v : Six.Site, ¬ (Six.touches e v ∧ Six.touches f v)

/-- The cap-one polynomial counts graph matchings directly as edge subsets. -/
noncomputable def count (n : ℕ) : ℝ[X] :=
  ∑ m ∈ (Six.grid n).powerset.filter IsMatching, X ^ m.card

def claim : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ (r : Fin n → ℝ) (s : Fin (n + 1) → ℝ),
      (count n).natDegree = n ∧ (count (n + 1)).natDegree = n + 1 ∧
      StrictAnti r ∧ StrictAnti s ∧ (∀ i, r i < 0) ∧ (∀ i, s i < 0) ∧
      (count n).roots = (Finset.univ.image r).val ∧
      (count (n + 1)).roots = (Finset.univ.image s).val ∧
      ∀ i : Fin n, s i.succ < r i ∧ r i < s i.castSucc

end CapOneStatement
