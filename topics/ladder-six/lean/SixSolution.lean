import SixConnectivity
import SixTransfer
import SixCalcRows
import SixLaguerre

namespace Six
open Polynomial

/-- The counterexample uses the original sum over finite sets of graph pieces. -/
theorem witness :
    ((poly 6 89).derivative.eval (-33/5))^2 -
      (poly 6 89).eval (-33/5) * (poly 6 89).derivative.derivative.eval (-33/5) < 0 := by
  rw [poly_output]
  exact negative

private theorem nonsplit (p : ℝ[X]) (x : ℝ)
    (h : (p.derivative.eval x)^2 - p.eval x * p.derivative.derivative.eval x < 0) :
    ¬ p.Splits := fun hs => not_lt_of_ge (laguerre p hs x) h

theorem original : originalClaim := by
  have h := nonsplit (poly 6 89) (-33/5) witness
  exact ⟨h, exists_nonreal_root _ h, violates h⟩

#print axioms poly_output
#print axioms connected_iff_noCut
#print axioms witness
#print axioms original
#print original
end Six
