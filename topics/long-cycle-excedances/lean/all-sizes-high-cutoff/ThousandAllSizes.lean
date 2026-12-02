import SharpFiniteCriterion
import UpperFourDeterminant
import UpperSix1000Determinant

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite Real OpenMathResearch.LongCycleExcedances

/-- Original adjacent strict-excedance rows at every size and cutoff at least one thousand. -/
theorem original_all_sizes_at_1000 {n k : ℕ} (hk : 1000≤k) (hkn : k≤n) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  by_cases large : 10000≤n
  · exact original_all_large_sizes large (by omega) hkn
  by_cases first : n<2*k
  · exact original_through_first_split (by omega) hkn first
  by_cases high : 6*k≤n
  · exact original_interlacing_four_intermediate_ranges (Or.inr (Or.inl ⟨hk,high,by omega⟩))
  apply original_intermediate_interlacing_of_seam (by omega) (by omega) hkn
    (original_intermediate_exterior_roots_from_two (by omega) (by omega) (by omega) (by omega))
  intro θ hS hC hmid
  by_cases low : n≤4*k
  · have h := (show (0:ℝ) < 64071/10^6 by norm_num).trans
      (original_small_aspect_determinant_at_1000 hk (by omega) low hS hC hmid)
    simpa only [scaledOriginalDeterminant,angularOriginalRow_eq_eval] using h
  · have h := (show (0:ℝ) < 197803/10^6 by norm_num).trans
      (original_middle_aspect_determinant_at_1000 hk (by omega) (by omega) hS hC hmid)
    simpa only [scaledOriginalDeterminant,angularOriginalRow_eq_eval] using h

#print axioms original_all_sizes_at_1000
end RepositoryQuotientAudit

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
