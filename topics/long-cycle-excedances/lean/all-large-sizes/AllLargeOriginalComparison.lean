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

#print axioms from_large_lower_size
#print axioms from_large_cutoff
end LargeSizeStatementComparison
