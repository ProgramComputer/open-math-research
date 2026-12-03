import ExactInsertionTable
import ActiveSignArithmetic

set_option autoImplicit false

namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances FiniteSigns TruncatedRows

/-- Authenticate a common retained coefficient range after checking exact
insertion from the stored cutoff row and zero rows below the cutoff. -/
theorem original_prefix_of_stored_recurrence {k limit width : ℕ} (hk : 2 ≤ k)
    (row : ℕ → List ℕ)
    (hshort : ∀ m < k, ∀ i < width, exactListRead (row m) i = 0)
    (hseed : ∀ i < width, exactListRead (row k) i = compactCycleWeight k i)
    (hsteps : ∀ m, k ≤ m → m < limit → ∀ i < width,
      exactListRead (row (m+1)) i = exactListStep k m (exactListRead (row k)) (row m) (row (m+1-k)) i)
    {n : ℕ} (hn : n ≤ limit) (hl : (row n).length ≤ width) :
    ∀ i < (row n).length, (coefficient (row n) i : ℝ) = (canonicalReducedRow n k).coeff i := by
  have hcounts := exactListTable_reads hk row hshort hseed (by
    intro m hm hM i hi
    rw [hsteps m hm hM i hi,exactListStep_eq,exactListStep_eq]
    cases i with
    | zero => rfl
    | succ i =>
      simp only [positiveStep]
      congr 2
      apply Finset.sum_congr rfl
      intro j hj
      rw [hseed j (by have := Finset.mem_range.mp hj; omega)])
  intro i hi
  change (exactListRead (row n) i:ℝ) = (canonicalReducedRow n k).coeff i
  rw [hcounts n hn i (by omega),originalReducedCount_eq]

#print axioms original_prefix_of_stored_recurrence
end RepositoryQuotientAudit
