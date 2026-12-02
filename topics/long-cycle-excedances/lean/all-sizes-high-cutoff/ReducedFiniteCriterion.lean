import OriginalAllSizesHighCutoff
import LiteralCycleLengthStatement

set_option autoImplicit false
namespace LargeSizeStatementComparison
open LongCycles LongCycleFinite RepositoryQuotientAudit OpenMathResearch.LongCycleExcedances

/-- It suffices to check the reduced rows of old size at least twice the
cutoff, below the new all-size cutoff and the settled large-size range. -/
theorem reduced_all_cutoffs_iff_finite_3334 :
    (∀ k n : ℕ, 8 ≤ k → k ≤ n →
      StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2)) ↔
    (∀ k n : ℕ, 8 ≤ k → k < 3334 → 2*k ≤ n → n < 10000 →
      StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2)) := by
  constructor
  · intro all k n hk _ hkn _
    exact all k n hk (by omega)
  · intro finite k n hk hkn
    by_cases large : 10000 ≤ n
    · exact (original_all_large_sizes large hk hkn).1
    by_cases cutoff : 3334 ≤ k
    · exact (original_all_sizes_cutoff_3334 cutoff hkn).1
    by_cases first : n < 2*k
    · exact (original_through_first_split hk hkn first).1
    exact finite k n hk (by omega) (by omega) (by omega)

/-- The independently specified sums over permutations have the same
reduced finite criterion for their complete root factorization claim. -/
theorem literal_all_cutoffs_iff_finite_3334 :
    (∀ k n : ℕ, 8 ≤ k → k ≤ n → LiteralCycleLengthStatement.consecutive n k) ↔
    (∀ k n : ℕ, 8 ≤ k → k < 3334 → 2*k ≤ n → n < 10000 →
      LiteralCycleLengthStatement.consecutive n k) := by
  constructor
  · intro all k n hk _ hkn _
    exact all k n hk (by omega)
  · intro finite k n hk hkn
    by_cases large : 10000 ≤ n
    · exact LiteralCycleLengthStatement.consecutive_of_strict (by omega) (by omega)
        (original_all_large_sizes large hk hkn).1
    by_cases cutoff : 3334 ≤ k
    · exact LiteralCycleLengthStatement.consecutive_of_strict (by omega) (by omega)
        (original_all_sizes_cutoff_3334 cutoff hkn).1
    by_cases first : n < 2*k
    · exact LiteralCycleLengthStatement.consecutive_of_strict (by omega) (by omega)
        (original_through_first_split hk hkn first).1
    exact finite k n hk (by omega) (by omega) (by omega)

#check @reduced_all_cutoffs_iff_finite_3334
#check @literal_all_cutoffs_iff_finite_3334
#print axioms reduced_all_cutoffs_iff_finite_3334
#print axioms literal_all_cutoffs_iff_finite_3334
end LargeSizeStatementComparison
