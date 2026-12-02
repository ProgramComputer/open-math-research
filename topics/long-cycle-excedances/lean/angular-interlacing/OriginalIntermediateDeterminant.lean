import IntermediateLiteralInterlacing
import RepositoryBoundedInterlacing
import OriginalFiniteExterior
import IntermediateOrderedExterior

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite Real OpenMathResearch.LongCycleExcedances

/-- A positive unpointed determinant throughout the intermediate angular band
supplies the literal adjacent root lists. The exterior witnesses are already
checked on either side of size 1000. -/
theorem original_bounded_intermediate_interlacing_of_determinant {n k : ℕ}
    (hn : 251 ≤ n) (hN : n < 10000) (hk : 8 ≤ k) (hkn : 2*k ≤ n) (haspect : n ≤ 20*k)
    (hD : ∀ θ : ℝ, 0 < sin θ → 0 ≤ cos θ → 6/5 ≤ (n:ℝ)*sin θ^2 →
      0 < scaledOriginalDeterminant k n θ) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  apply original_intermediate_interlacing_of_seam (by omega) (by omega) (by omega)
  · by_cases small : n < 1000
    · exact original_small_intermediate_ordered_exterior hn small hk hkn
    · exact original_intermediate_exterior_roots_from_two (by omega) hN hkn haspect
  · intro θ hS hC hload
    simpa only [scaledOriginalDeterminant, angularOriginalRow_eq_eval] using hD θ hS hC hload

#print axioms original_bounded_intermediate_interlacing_of_determinant
end RepositoryQuotientAudit
