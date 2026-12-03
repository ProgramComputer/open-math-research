import OriginalOccupationInterlacing
import OccupationCutoff200Slabs

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite OpenMathResearch.LongCycleExcedances OccupationCertificate

theorem original_cutoff_200_occupation_range {n k : ℕ} (hN : n < 10000) (hk : 200 ≤ k)
    (hl : 6*k ≤ n) (hu : n ≤ 15*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
      WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  have hpos : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlo : 6 ≤ aspect n k := (le_div_iff₀ hpos).mpr (by exact_mod_cast hl)
  have hhi : aspect n k ≤ 15 := (div_le_iff₀ hpos).mpr (by exact_mod_cast hu)
  obtain ⟨s,⟨c⟩,h⟩ := cutoff_200_certificate (a:=0) hk hlo hhi
  exact original_occupation_interlacing (by omega) hN (by omega) (by omega) (by omega) s c
    h.minCutoff h.maxCutoff h.lower h.upper (Nat.eq_zero_of_le_zero h.minAngle)

#print axioms original_cutoff_200_occupation_range
end RepositoryQuotientAudit
