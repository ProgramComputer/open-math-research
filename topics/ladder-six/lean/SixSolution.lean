import SixConnectivity
import SixTransfer
import SixCalcRows
import SixLaguerre

namespace Six
open Polynomial

/-- The counterexample uses the original sum over finite sets of graph pieces. -/
theorem witness :
    let p := poly 6 89
    (p.derivative.eval (-33/5))^2 - p.eval (-33/5) * p.derivative.derivative.eval (-33/5) < 0 := by
  rw [poly_output]
  exact negative

theorem original : originalClaim := by
  have h : ¬ (poly 6 89).Splits := fun hs =>
    not_lt_of_ge (laguerre _ hs (-33/5)) witness
  exact ⟨h, exists_nonreal_root _ h, violates h⟩

#print axioms poly_output
#print axioms connected_iff_noCut
#print axioms witness
#print axioms original
#print original
end Six
