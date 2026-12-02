import SmallRowOrderedRoots
import SuppressionComplete

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real LongCycles OpenMathResearch.LongCycleExcedances

/-- Ordered exterior roots of the original row with alternating successor signs,
for all intermediate cutoffs and old row sizes from 251 through 999. -/
theorem original_small_intermediate_ordered_exterior {n k : ℕ} (hn : 251≤n) (hN : n<1000)
    (hk : 8≤k) (hkn : 2*k≤n) :
    ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-exteriorIntegerSeamLog n) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i) := by
  apply original_small_row_roots_of_suppression hn (by omega) (by omega) (by omega)
  intro h hh hc
  exact original_small_intermediate_suppression hn hN hk hkn hh hc

#check @original_small_intermediate_ordered_exterior
#print axioms original_small_intermediate_ordered_exterior
end RepositoryQuotientAudit
