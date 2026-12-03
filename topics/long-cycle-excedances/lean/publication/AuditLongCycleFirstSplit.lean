import RepositoryThroughFirstSplit
import LiteralCycleLengthStatement

set_option autoImplicit false
namespace AuditLongCycleFirstSplit

theorem original {n k : ℕ} (hk : 8 ≤ k) (lo : k ≤ n) (hi : n < 2*k) :
    LiteralCycleLengthStatement.consecutive n k :=
  LiteralCycleLengthStatement.consecutive_of_strict (by omega) (by omega)
    (OpenMathResearch.LongCycleExcedances.original_through_first_split hk lo hi).1

#print axioms original
end AuditLongCycleFirstSplit
