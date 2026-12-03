import OriginalOccupationPhaseWindow
import OccupationPhysicalSlabs

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite Real OpenMathResearch.LongCycleExcedances OccupationCertificate

/-- For a successful physical table entry, only the earlier original windows
must be supplied. The same assertion applies to empty and nonempty prefixes. -/
theorem original_physical_occupation_range {n k e v : ℕ}
    (hn : 251 ≤ n) (hN : n < 10000) (hk : 8 ≤ k) (hkn : 2*k ≤ n) (haspect : n ≤ 20*k)
    (check : physicalRegion n k e v=true)
    (lower : ∀ j : ℕ, uniformJoinRank n+1 ≤ j → j+1 ≤ n/2 → j < e →
      ∃ l u : ℝ, exp (-angleCoordinate (integerPhaseAngle n j)) < l ∧
        u < exp (-angleCoordinate (integerPhaseAngle n (j+1))) ∧
        intermediateWindow (enumerator n k).divX (enumerator (n+1) k).divX j l u) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
      WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  obtain ⟨s,⟨c⟩,hK,hl,hx,physical⟩ := physical_occupation_certificate check
  exact original_interlacing_of_physical_entrance c hn hN hk hkn haspect hK hl hx physical lower

#print axioms original_physical_occupation_range
end RepositoryQuotientAudit
