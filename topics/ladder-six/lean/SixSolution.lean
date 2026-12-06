import SixConnectivity
import SixTransfer
import SixCalcRows
import SixLaguerre

namespace Six
open Polynomial

/-- The strict Laguerre obstruction at the fixed rational evaluation point. -/
def Bad (p : ℝ[X]) : Prop :=
  (p.derivative.eval (-33/5))^2 - p.eval (-33/5) * p.derivative.derivative.eval (-33/5) < 0

/-- The counterexample uses the original sum over finite sets of graph pieces. -/
theorem witness : Bad (poly 6 89) := by
  rw [poly_output]
  exact negative

private theorem nonsplit (p : ℝ[X]) (h : Bad p) : ¬ p.Splits :=
  fun hs => not_lt_of_ge (laguerre p hs (-33/5)) h

private theorem conclude (p : ℝ[X]) (obstruction : ¬ p.Splits → ¬ cutoff)
    (sign : Bad p) :
    ¬ p.Splits ∧
    (∃ z : ℂ, (p.map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0) ∧ ¬ cutoff := by
  have h := nonsplit p sign
  exact ⟨h, exists_nonreal_root p h, obstruction h⟩

attribute [local irreducible] poly boards grid Bad in
theorem original : originalClaim := by
  unfold originalClaim
  apply conclude
  · apply violates
  · apply Six.witness

#print axioms poly_output
#print axioms connected_iff_noCut
#print axioms witness
#print axioms original
#print original
end Six
