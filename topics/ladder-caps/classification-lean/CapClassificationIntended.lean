import SixGraph
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic

namespace FiniteLadderCap.Intended

open Polynomial
open scoped Classical

/-- The weight is one factor of the indeterminate for each connected piece.
Pieces are nonempty by connectivity and have disjoint vertex sets. -/
noncomputable def enumerate (cap width : ℕ) : ℝ[X] :=
  ∑ packing ∈ (Six.grid width).powerset.powerset.filter
      (fun packing => Six.Valid packing ∧ Six.Small cap packing),
    X ^ packing.card

/-- A direct formulation of the finite-cap classification over graph
packings, together with a positive-width complex-root obstruction. -/
def statement : Prop :=
  (∀ cap : ℕ, 1 ≤ cap →
    ((∀ width : ℕ, 1 ≤ width →
      ∃ (current : Fin width → ℝ) (next : Fin (width+1) → ℝ),
        (enumerate cap width).natDegree = width ∧
        (enumerate cap (width+1)).natDegree = width+1 ∧
        StrictAnti current ∧ StrictAnti next ∧
        (∀ i, current i < 0) ∧ (∀ i, next i < 0) ∧
        (enumerate cap width).roots = (Finset.univ.image current).val ∧
        (enumerate cap (width+1)).roots = (Finset.univ.image next).val ∧
        ∀ i : Fin width, next i.succ < current i ∧ current i < next i.castSucc) ↔ cap ≤ 5)) ∧
  ∀ cap : ℕ, 6 ≤ cap → ∃ width : ℕ, 1 ≤ width ∧
    ∃ z : ℂ, ((enumerate cap width).map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0

end FiniteLadderCap.Intended
