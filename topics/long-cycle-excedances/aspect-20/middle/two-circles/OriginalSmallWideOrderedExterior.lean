import SmallWidePhaseCap
import SmallRowSignedWindow
import OrderedWindowSample
import SuppressionComplete

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances LongCycles LongCycleFinite Real

/-- The signed exterior roots of the actual old row, with strict position
before the four-fifths sample, including the root in the last window. -/
theorem original_small_wide_ordered_exterior {n k : ℕ}
    (hn : 251 ≤ n) (hN : n < 1000) (hk : 8 ≤ k) (hkn : 2*k ≤ n) :
    ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-smallWideJoinLog n) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i) := by
  have hk₂ : 2 ≤ k := by omega
  have hkn' : k ≤ n := by omega
  apply original_ordered_roots_before_sample hn hk₂ hkn'
    (original_small_window_before_four_fifths hn hk₂ hkn')
  intro i
  exact original_small_signed_window_of_suppression hn (by omega) hk₂ hkn'
    (Nat.succ_pos i.val) i.isLt
    (original_small_intermediate_suppression hn hN hk hkn (Nat.succ_pos i.val) i.isLt)

#print axioms original_small_wide_ordered_exterior
end RepositoryQuotientAudit
