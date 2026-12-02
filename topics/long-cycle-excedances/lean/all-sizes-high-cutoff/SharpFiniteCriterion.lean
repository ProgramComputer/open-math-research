import SharpAllSizes
import ReducedFiniteCriterion

set_option autoImplicit false
noncomputable section
namespace LargeSizeStatementComparison
open RepositoryQuotientAudit OpenMathResearch.LongCycleExcedances

/-- The four previously separated ranges, expressed at the true lower size. -/
def insideIntermediateBands (k n : ℕ) : Prop :=
  (1667 ≤ k ∧ 4*k ≤ n ∧ n ≤ 6*k) ∨ (1000 ≤ k ∧ 6*k ≤ n ∧ n ≤ 10*k) ∨
  (625 ≤ k ∧ 10*k ≤ n ∧ n ≤ 16*k) ∨ (455 ≤ k ∧ 16*k ≤ n ∧ n ≤ 20*k)

/-- Exact finite criterion in terms of the least-period permutation sums. -/
theorem literal_all_cutoffs_iff_remaining_pairs :
    (∀ k n : ℕ, 8 ≤ k → k ≤ n → LiteralCycleLengthStatement.consecutive n k) ↔
    (∀ k n : ℕ, 8 ≤ k → k < 1667 → 2*k ≤ n → n < 10000 →
      ¬ insideIntermediateBands k n → LiteralCycleLengthStatement.consecutive n k) := by
  constructor
  · intro all k n hk _ hkn _ _
    exact all k n hk (by omega)
  · intro finite k n hk hkn
    by_cases large : 10000 ≤ n
    · exact LiteralCycleLengthStatement.consecutive_of_strict (by omega) (by omega)
        (original_all_large_sizes large hk hkn).1
    by_cases cutoff : 1667 ≤ k
    · exact LiteralCycleLengthStatement.consecutive_of_strict (by omega) (by omega)
        (original_all_sizes_at_1667 cutoff hkn).1
    by_cases first : n < 2*k
    · exact LiteralCycleLengthStatement.consecutive_of_strict (by omega) (by omega)
        (original_through_first_split hk hkn first).1
    by_cases band : insideIntermediateBands k n
    · exact LiteralCycleLengthStatement.consecutive_of_strict (by omega) (by omega)
        (original_interlacing_four_intermediate_ranges band).1
    exact finite k n hk (by omega) (by omega) (by omega) band

#check @literal_all_cutoffs_iff_remaining_pairs
#print axioms literal_all_cutoffs_iff_remaining_pairs
end LargeSizeStatementComparison
