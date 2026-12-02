import OriginalOccupationInterlacing
import OccupationEarlySlabs

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite OpenMathResearch.LongCycleExcedances OccupationCertificate

/-- The full original interlacing theorem on the first boundary and the
entire interval of aspects from three through four. -/
theorem original_early_occupation_ranges {n k : ℕ} (hn : 251 ≤ n) (hN : n < 10000)
    (region : n+1=3*k ∨ (3*k ≤ n ∧ n ≤ 4*k)) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
      WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  obtain ⟨s,⟨c⟩,h⟩ := early_occupation_certificate hn (by omega) region
  exact original_occupation_interlacing hn hN (by omega) (by omega) (by omega) s c h.minCutoff h.maxCutoff
    h.lower h.upper (Nat.eq_zero_of_le_zero h.minAngle)

#print axioms original_early_occupation_ranges
end RepositoryQuotientAudit
