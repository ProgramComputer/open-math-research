import OriginalCompleteAtLeastEight
import RepositoryOriginalAllCutoffs

set_option autoImplicit false
namespace RepositoryQuotientAudit

/-- Complete factorizations of the original consecutive permutation sums at
every minimum cycle length from three, with the larger row on both ends. -/
theorem original_long_cycle_excedance_conjecture : OriginalLongCycleExcedanceConjecture :=
  original_long_cycle_excedance_conjecture_of_at_least_eight literal_complete_at_least_eight

#print OriginalLongCycleExcedanceConjecture
#print LiteralCycleLengthStatement.row
#print LiteralCycleLengthStatement.consecutive
#print axioms original_long_cycle_excedance_conjecture
end RepositoryQuotientAudit
