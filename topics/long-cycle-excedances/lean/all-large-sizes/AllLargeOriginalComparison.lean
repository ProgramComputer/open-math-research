import OriginalAllLargeSizes
import LiteralCycleLengthStatement

set_option autoImplicit false
namespace LargeSizeStatementComparison

/-- Complete factorizations of the sums over permutations whose literal cycle
periods meet the cutoff, at every admissible large lower size. -/
theorem from_large_lower_size {n k : ℕ} (hn : 10000 ≤ n) (hk : 8 ≤ k) (hkn : k ≤ n) :
    LiteralCycleLengthStatement.consecutive n k :=
  LiteralCycleLengthStatement.consecutive_of_strict (by omega) (by omega)
    (RepositoryQuotientAudit.original_all_large_sizes hn hk hkn).1

/-- At cutoff 5000 and above the comparison applies to every lower size. -/
theorem from_large_cutoff {n k : ℕ} (hk : 5000 ≤ k) (hkn : k ≤ n) :
    LiteralCycleLengthStatement.consecutive n k :=
  LiteralCycleLengthStatement.consecutive_of_strict (by omega) (by omega)
    (RepositoryQuotientAudit.original_all_sizes_large_cutoff hk hkn).1

/-- For cutoffs at least eight, checking the indicated finite region is
equivalent to checking every original adjacent pair. -/
theorem all_cutoffs_iff_finite :
    (∀ k n : ℕ, 8 ≤ k → k ≤ n → LiteralCycleLengthStatement.consecutive n k) ↔
    (∀ k n : ℕ, 8 ≤ k → k < 5000 → k ≤ n → n < 10000 →
      LiteralCycleLengthStatement.consecutive n k) := by
  constructor
  · intro all k n hk _ hkn _
    exact all k n hk hkn
  · intro finite k n hk hkn
    by_cases large : 10000 ≤ n
    · exact from_large_lower_size large hk hkn
    by_cases cutoff : 5000 ≤ k
    · exact from_large_cutoff cutoff hkn
    exact finite k n hk (by omega) hkn (by omega)

#print LiteralCycleLengthStatement.row
#print LiteralCycleLengthStatement.consecutive
#check @from_large_lower_size
#check @from_large_cutoff
#check @all_cutoffs_iff_finite
#print axioms all_cutoffs_iff_finite
#print axioms from_large_lower_size
#print axioms from_large_cutoff
end LargeSizeStatementComparison
