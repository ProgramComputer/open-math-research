import TwoCycleOriginalDeterminant
import PointedMiddleInterlacing
import OriginalFiniteExterior
import IntermediateOrderedExterior

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real LongCycles LongCycleFinite OpenMathResearch.LongCycleExcedances

/-- Whole-polynomial interlacing for the actual intermediate two-cycle
range, using the original successor at unchanged cutoff. -/
theorem original_intermediate_two_cycle_interlacing {n k : ℕ} (hn : 251 ≤ n)
    (hN : n < 10000) (hk : 8 ≤ k) (hlo : 2*k ≤ n) (hhi : n+1 < 3*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  apply original_interlacing_from_pointed_middle (by omega) (by omega) (by omega)
  · intro θ hS hC hU
    exact (by norm_num : (0:ℝ)<1/12).trans (two_cycle_original_determinant (by omega : 192 ≤ n)
      (by omega : 2 ≤ k) hlo hhi hS hC hU)
  · by_cases hs : n < 1000
    · exact original_small_intermediate_ordered_exterior hn hs hk hlo
    · exact original_intermediate_exterior_roots_from_two (by omega) hN hlo (by omega)

#print axioms original_intermediate_two_cycle_interlacing
end RepositoryQuotientAudit
