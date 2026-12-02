import OriginalHighExterior
import RepositoryMediumWideRootTransfer
import IntermediateCauchyOriginal
import RepositorySmallMinorSums
import RepositoryWideInterlacing

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances LongCycles LongCycleFinite Real

/-- Complete interlacing of the actual old and successor rows from size one
thousand, at aspect one hundred or at aspect forty-eight for cutoffs at
least one hundred. -/
theorem original_intermediate_wide_interlacing {n k : ℕ} (hn : 1000 ≤ n) (hk : 8 ≤ k)
    (region : 100*k ≤ n ∨ (100 ≤ k ∧ 48*k ≤ n)) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  have h48 : 48*k ≤ n := by omega
  by_cases large : 10000 ≤ n
  · exact original_wide_aspect_interlacing large hk h48
  have exterior := original_high_aspect_ordered_exterior hn (by omega) (by omega : 2 ≤ k)
    (by omega : 20*k ≤ n)
  by_cases high : 100 ≤ k
  · exact original_medium_wide_interlacing_of_exterior high h48 exterior
  have aspect : 100*k ≤ n := by omega
  have K : (0:ℝ)<k := Nat.cast_pos.mpr (by omega)
  have x : 48 ≤ (n:ℝ)/k := (le_div_iff₀ K).mpr (by exact_mod_cast h48)
  apply original_wide_interlacing_of_centered_and_exterior hn hk (by omega) _ exterior
  intro s hs
  apply centered_rows_from_original_fourier_bounds (by omega : 2 ≤ k) hs x
  · exact original_intermediate_normalized_fourier_errors hn (by omega) aspect hk (by omega) hs
  · exact fun hR I => original_small_cutoff_minor_sums_of_aspect aspect hk (by omega) hs hR I

#check @original_intermediate_wide_interlacing
#print axioms original_intermediate_wide_interlacing
end RepositoryQuotientAudit
