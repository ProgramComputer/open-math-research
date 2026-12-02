import ThousandAllSizes
import SharpFiniteCriterion

set_option autoImplicit false
noncomputable section
namespace LargeSizeStatementComparison
open RepositoryQuotientAudit OpenMathResearch.LongCycleExcedances

/-- The universal statement is equivalent to its restriction to the remaining
finite pairs, expressed directly with the least periods of permutations. -/
theorem literal_all_cutoffs_iff_remaining_below_1000 :
    (∀ k n : ℕ, 8≤k → k≤n → LiteralCycleLengthStatement.consecutive n k) ↔
    (∀ k n : ℕ, 8≤k → k<1000 → 2*k≤n → n<10000 →
      ¬insideIntermediateBands k n → LiteralCycleLengthStatement.consecutive n k) := by
  constructor
  · intro all k n hk _ hn _ _
    exact all k n hk (by omega)
  · intro rem
    apply literal_all_cutoffs_iff_remaining_pairs.mpr
    intro k n hk _ hn hN band
    by_cases high : 1000≤k
    · exact LiteralCycleLengthStatement.consecutive_of_strict (by omega) (by omega)
        (original_all_sizes_at_1000 high (by omega : k≤n)).1
    exact rem k n hk (by omega) hn hN band

#check @literal_all_cutoffs_iff_remaining_below_1000
#print axioms literal_all_cutoffs_iff_remaining_below_1000
end LargeSizeStatementComparison
