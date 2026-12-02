import IntermediateMixedWindows
import OriginalFiniteExterior
import IntermediateOrderedExterior

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite Real OpenMathResearch.LongCycleExcedances

/-- Across the complete bounded intermediate region, the checked signed
exterior and reciprocity leave only mixed windows on the integer phase cells. -/
theorem original_bounded_intermediate_interlacing_of_cells {n k : ℕ}
    (hn : 251 ≤ n) (hN : n < 10000) (hk : 8 ≤ k) (hkn : 2*k ≤ n) (haspect : n ≤ 20*k)
    (middle : ∀ j : ℕ, uniformJoinRank n+1 ≤ j → j+1 ≤ n/2 →
      ∃ l u : ℝ, exp (-angleCoordinate (integerPhaseAngle n j)) < l ∧
        u < exp (-angleCoordinate (integerPhaseAngle n (j+1))) ∧
        intermediateWindow (enumerator n k).divX (enumerator (n+1) k).divX j l u) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  apply original_interlacing_of_mixed_phase_cells (by omega) (by omega) (by omega) _ middle
  by_cases small : n < 1000
  · exact original_small_intermediate_ordered_exterior hn small hk hkn
  · exact original_intermediate_exterior_roots_from_two (by omega) hN hkn haspect

#print axioms original_bounded_intermediate_interlacing_of_cells
end RepositoryQuotientAudit
