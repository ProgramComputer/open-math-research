import OriginalOccupationInterlacing
import OccupationAdaptiveRanges

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite OpenMathResearch.LongCycleExcedances OccupationCertificate

theorem original_adaptive_occupation_range {n k : ℕ} (hn : 251 ≤ n) (hN : n < 10000)
    (hk : 8 ≤ k) (hlo : 2*k ≤ n) (hhi : n ≤ 20*k) (region : adaptiveRegion n k=true) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
      WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  obtain ⟨s,⟨c⟩,h⟩ := adaptive_occupation_certificate (by omega) region
  exact original_occupation_interlacing hn hN hk hlo hhi s c h.minCutoff h.maxCutoff
    h.lower h.upper (Nat.eq_zero_of_le_zero h.minAngle)

#print axioms original_adaptive_occupation_range
end RepositoryQuotientAudit
