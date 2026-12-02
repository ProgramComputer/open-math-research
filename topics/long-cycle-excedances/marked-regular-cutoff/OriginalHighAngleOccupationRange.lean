import OriginalOccupationPhaseWindow
import OccupationHighAngleSlabs
import GridLaterBudgets

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite Real OpenMathResearch.LongCycleExcedances OccupationCertificate

/-- The entire finite high-angle range needs only the original signed
windows below the entrance, which may coincide with the first rank. -/
theorem original_high_angle_occupation_range {n k e : ℕ} (hn : 251 ≤ n) (hN : n < 1000)
    (hl : 4*k ≤ n) (hu : n ≤ 20*k)
    (hc : occupationEntranceCheck n k e (if n < 7*k then 7 else 5)=true)
    (lower : ∀ j : ℕ, uniformJoinRank n+1 ≤ j → j+1 ≤ n/2 → j < e →
      ∃ l u : ℝ, exp (-angleCoordinate (integerPhaseAngle n j)) < l ∧
        u < exp (-angleCoordinate (integerPhaseAngle n (j+1))) ∧
        intermediateWindow (enumerator n k).divX (enumerator (n+1) k).divX j l u) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
      WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  have hk : 0 < k := by omega
  have hpos : (0:ℚ) < k := by exact_mod_cast hk
  have hlo : 4 ≤ aspect n k := (le_div_iff₀ hpos).mpr (by exact_mod_cast hl)
  have hhi : aspect n k ≤ 20 := (div_le_iff₀ hpos).mpr (by exact_mod_cast hu)
  have heq : aspect n k < 7 ↔ n < 7*k := by
    rw [aspect,div_lt_iff₀ hpos]
    exact_mod_cast Iff.rfl
  have ha : (if aspect n k < 7 then 7 else 5 : ℕ) ≤ (if n < 7*k then 7 else 5) := by rw [heq]
  obtain ⟨s,⟨c⟩,h⟩ := high_angle_certificate hn (by omega) hk hlo hhi ha
  exact original_occupation_interlacing_of_lower_windows c hn hN (by omega) (by omega)
    h.minCutoff h.maxCutoff h.lower h.upper h.minAngle hc lower

/-- A successful integer test at the first middle rank leaves no lower
windows. All hypotheses in this complete interlacing statement are decidable. -/
theorem original_first_rank_occupation_interlacing {n k : ℕ} (hn : 251 ≤ n) (hN : n < 1000)
    (hl : 4*k ≤ n) (hu : n ≤ 20*k)
    (hc : occupationEntranceCheck n k (OpenMathResearch.FiniteIncrement.rankCenter n+1)
      (if n < 7*k then 7 else 5)=true) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
      WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  apply original_high_angle_occupation_range hn hN hl hu hc
  intro j first _ earlier
  have h := OpenMathResearch.FiniteIncrement.rankCenter_eq_floor n
  change OpenMathResearch.FiniteIncrement.rankCenter n=uniformJoinRank n at h
  omega

#print axioms original_high_angle_occupation_range
#print axioms original_first_rank_occupation_interlacing
end RepositoryQuotientAudit
