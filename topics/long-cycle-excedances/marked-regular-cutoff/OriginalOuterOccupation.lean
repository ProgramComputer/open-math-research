import OriginalEarlyOccupationRanges
import OriginalAdaptiveOccupationRange
import OccupationAllAdaptiveAngles
import TwoCycleOriginalInterlacing
import OriginalIntermediateTwoCircleInterlacing
import OriginalIntermediateAspect18Interlacing
import IntermediateOriginalInterlacing
import OriginalAllLargeSizes
import RepositoryThroughFirstSplit
import LiteralCycleLengthStatement

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite OpenMathResearch.LongCycleExcedances OccupationCertificate

/-- Either a sufficiently large cutoff or a sufficiently large lower size
gives the full root lists for the original adjacent permutation rows. -/
theorem original_all_sizes_outer_occupation {n k : ℕ} (hk : 8 ≤ k) (hkn : k ≤ n)
    (outer : 223 ≤ k ∨ 3996 ≤ n) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
      WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  by_cases big : 10000 ≤ n
  · exact original_all_large_sizes big hk hkn
  by_cases first : n < 2*k
  · exact original_through_first_split hk hkn first
  have lower : 251 ≤ n := by omega
  by_cases wide : 20*k ≤ n
  · exact original_intermediate_aspect20_interlacing (by omega) (by omega) hk wide
  by_cases last : 18*k ≤ n
  · by_cases high : 455 ≤ k
    · exact original_interlacing_four_intermediate_ranges
        (Or.inr (Or.inr (Or.inr ⟨high,by omega,by omega⟩)))
    · exact original_intermediate_aspect18_interlacing (by omega) (by omega)
        (by omega) (by omega) last (by omega)
  by_cases two : n+1 < 3*k
  · exact original_intermediate_two_cycle_interlacing lower (by omega) hk (by omega) two
  by_cases early : n ≤ 4*k
  · exact original_early_occupation_ranges lower (by omega) (by omega)
  exact original_adaptive_occupation_range lower (by omega) hk (by omega) (by omega)
    (adaptiveRegion_above_223 (by omega) (by omega) (by omega))

/-- Literal least-cycle-length statement for the two universal outer ranges. -/
theorem literal_all_sizes_outer_occupation {n k : ℕ} (hk : 8 ≤ k) (hkn : k ≤ n)
    (outer : 223 ≤ k ∨ 3996 ≤ n) : LiteralCycleLengthStatement.consecutive n k :=
  LiteralCycleLengthStatement.consecutive_of_strict (by omega) (by omega)
    (original_all_sizes_outer_occupation hk hkn outer).1

#print axioms original_all_sizes_outer_occupation
#print axioms literal_all_sizes_outer_occupation
end RepositoryQuotientAudit
