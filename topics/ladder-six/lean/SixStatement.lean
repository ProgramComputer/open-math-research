import SixGraph
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Complex.Basic

namespace Six

open Polynomial
open scoped Classical

noncomputable def boards (s n : ℕ) : Finset Packing :=
  (grid n).powerset.powerset.filter fun p => Valid p ∧ Small s p

noncomputable def poly (s n : ℕ) : ℝ[X] := ∑ p ∈ boards s n, X ^ p.card

/-- Proposed classification of caps for which every adjacent pair has simple
negative roots and the roots of the larger ladder strictly interlace the smaller. -/
def cutoff : Prop :=
  ∀ s : ℕ, 1 ≤ s →
    ((∀ n : ℕ, 1 ≤ n →
      ∃ (r : Fin n → ℝ) (q : Fin (n + 1) → ℝ),
        (poly s n).natDegree = n ∧ (poly s (n + 1)).natDegree = n + 1 ∧
        StrictAnti r ∧ StrictAnti q ∧ (∀ i, r i < 0) ∧ (∀ i, q i < 0) ∧
        (poly s n).roots = (Finset.univ.image r).val ∧
        (poly s (n + 1)).roots = (Finset.univ.image q).val ∧
        ∀ i : Fin n, q i.succ < r i ∧ r i < q i.castSucc) ↔ s ≤ 6)

/-- The cap-six polynomial at 89 columns has a nonreal root and gives a
counterexample to the proposed classification. -/
def originalClaim : Prop :=
  ¬ (poly 6 89).Splits ∧
    (∃ z : ℂ, ((poly 6 89).map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0) ∧
    ¬ cutoff

end Six
