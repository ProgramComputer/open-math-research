import AdaptiveThresholdAgreement
import OriginalOuterOccupation
import OriginalSmallTwoCircleInterlacing
import OriginalLowerAspect13Interlacing
import OriginalMidAspectInterlacing
import OriginalCompanionBands
import OriginalProjectionRanges
import OriginalPhysicalResidual
import OriginalShortComplete

set_option autoImplicit false
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite OpenMathResearch.LongCycleExcedances

/-- The two full lists of roots at a common minimum cycle length. -/
theorem original_complete_at_least_eight {n k : ℕ} (hk : 8 ≤ k) (hkn : k ≤ n) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  refine complete_aspect_cover (P := fun m c =>
      StrictNegativeInterlacing (enumerator m c).divX (enumerator (m+1) c).divX (m-2) ∧
      WeakRealInterlacing (enumerator m c) (enumerator (m+1) c))
    @original_through_first_split @original_all_sizes_outer_occupation
    @original_short_complete @original_physical_residual
    @original_small_intermediate_aspect20_interlacing @original_intermediate_aspect20_interlacing
    @original_lower_aspect13_interlacing @original_intermediate_two_cycle_interlacing
    @original_early_occupation_ranges ?_
    @original_projection10_interlacing @original_projection11_interlacing
    @original_projection12_interlacing @original_companion_aspect13_interlacing
    @original_companion_aspect14_interlacing @original_mid_aspect15_interlacing
    @original_mid_aspect16_interlacing @original_intermediate_aspect18_interlacing hk hkn
  intro m c hm hM hc hlo hhi h
  rw [coveredByAdaptive_eq] at h
  exact original_adaptive_occupation_range hm hM hc hlo hhi h

theorem literal_complete_at_least_eight (k n : ℕ) (hk : 8 ≤ k) (hkn : k ≤ n) :
    LiteralCycleLengthStatement.consecutive n k :=
  LiteralCycleLengthStatement.consecutive_of_strict (by omega) (by omega)
    (original_complete_at_least_eight hk hkn).1

#print axioms original_complete_at_least_eight
#print axioms literal_complete_at_least_eight
end RepositoryQuotientAudit
