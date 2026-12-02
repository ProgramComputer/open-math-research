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

end RepositoryQuotientAudit
namespace LargeSizeStatementComparison
open RepositoryQuotientAudit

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
#print axioms RepositoryQuotientAudit.original_all_sizes_at_1667
#print axioms literal_all_cutoffs_iff_remaining_pairs
end LargeSizeStatementComparison
