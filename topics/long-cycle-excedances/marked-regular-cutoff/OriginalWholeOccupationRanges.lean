import OriginalOccupationInterlacing
import OccupationWholeBandSlabs

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite OpenMathResearch.LongCycleExcedances OccupationCertificate

/-- For the three complete aspect ranges, the generated rational certificates
give the original consecutive permutation root lists with no angular premise. -/
theorem original_whole_occupation_ranges {n k : ℕ} (hn : 251 ≤ n) (hN : n < 10000)
    (hk : 8 ≤ k) (region : n+1=3*k ∨ (3*k ≤ n ∧ n ≤ 4*k) ∨ (250 ≤ k ∧ 4*k ≤ n ∧ n ≤ 18*k)) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
      WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  have hkq : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have lower (b : ℕ) (h : b*k ≤ n) : (b:ℚ) ≤ aspect n k :=
    (le_div_iff₀ hkq).mpr (by exact_mod_cast h)
  have upper (b : ℕ) (h : n ≤ b*k) : aspect n k ≤ (b:ℚ) :=
    (div_le_iff₀ hkq).mpr (by exact_mod_cast h)
  have cert : HasCertificate (aspect n k) k 0 := by
    rcases region with h | ⟨h₁,h₂⟩ | ⟨hK,h₁,h₂⟩
    · exact boundary_certificate hn h
    · exact three_four_certificate hn (by omega) (lower 3 h₁) (upper 4 h₂)
    · exact large_cutoff_certificate hK (lower 4 h₁) (upper 18 h₂)
  obtain ⟨s,⟨c⟩,h⟩ := cert
  exact original_occupation_interlacing hn hN hk (by omega) (by omega) s c h.minCutoff h.maxCutoff
    h.lower h.upper (Nat.eq_zero_of_le_zero h.minAngle)

#print axioms original_whole_occupation_ranges
end RepositoryQuotientAudit
