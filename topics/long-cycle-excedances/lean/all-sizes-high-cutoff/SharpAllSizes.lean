import IntermediateLiteralInterlacing
import IntermediateOriginalInterlacing
import SharpSmallAspectDeterminant
import OriginalAllLargeSizes
import RepositoryThroughFirstSplit
import LiteralCycleLengthStatement

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite Real OpenMathResearch.LongCycleExcedances

/-- All admissible consecutive permutation rows at a cutoff of at least 1667. -/
theorem original_all_sizes_at_1667 {n k : ℕ} (hk : 1667 ≤ k) (hkn : k ≤ n) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  by_cases large : 10000 ≤ n
  · exact original_all_large_sizes large (by omega) hkn
  by_cases first : n < 2*k
  · exact original_through_first_split (by omega) hkn first
  by_cases small : n ≤ 4*k
  · apply original_intermediate_interlacing_of_seam (by omega) (by omega) hkn
    · exact original_exterior_roots_on_extended_ranges (by omega) (by omega)
        (Or.inr ⟨⟨by omega,by omega⟩,by omega,small⟩)
    · intro θ hS hC hmid
      have positive := (show (0:ℝ) < 33671/10^6 by norm_num).trans
        (original_small_aspect_determinant_at_1667 hk (by omega) small hS hC hmid)
      simpa only [scaledOriginalDeterminant,angularOriginalRow_eq_eval] using positive
  exact original_interlacing_four_intermediate_ranges (Or.inl ⟨hk,by omega,by omega⟩)

#print axioms original_all_sizes_at_1667
end RepositoryQuotientAudit
