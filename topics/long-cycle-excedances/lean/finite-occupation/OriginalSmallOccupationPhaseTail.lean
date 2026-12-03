import OriginalOccupationPhaseWindow
import OriginalPhaseTail

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite Real OpenMathResearch.LongCycleExcedances OccupationCertificate

/-- A finite lower prefix followed by the original occupation determinant
certifies a pair at any lower size with a checked physical entrance. -/
theorem original_occupation_interlacing_of_phase_tail {n k e v G : ℕ} {s : Slab}
    (c : SlabCertificate s) (hk : 2 ≤ k) (hkn : k ≤ n) (he : 0 < e) (hE : e ≤ n/2)
    (hK : s.minCutoff ≤ k) (hl : s.lower ≤ (n:ℚ)/k) (hx : (n:ℚ)/k ≤ s.upper)
    (check : occupationPhysicalCheck s n k e v G=true) (l u : ℕ → ℝ)
    (front : ∀ i < e-1, 0 < l i ∧
      u i < exp (-angleCoordinate (integerPhaseAngle n e)) ∧
      intermediateWindow (enumerator n k).divX (enumerator (n+1) k).divX (i+1) (l i) (u i))
    (ordered : ∀ i j : ℕ, i < j → j < e-1 → u i < l j) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
      WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  apply original_interlacing_of_phase_tail hk hkn he hE l u front ordered
  intro j hj hc
  exact original_physical_phase_window c (by omega) (by omega) hj hc hK hl hx check

#print axioms original_occupation_interlacing_of_phase_tail
end RepositoryQuotientAudit
