import OriginalOrderedWindows
import SmallRowSignedWindow

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real LongCycles OpenMathResearch.LongCycleExcedances

/-- The actual old row has ordered negative roots before the first middle
sample, with alternating strict successor signs, given rank suppression. -/
theorem original_small_row_roots_of_suppression {n k : ℕ} (hn : 251 ≤ n) (hN : n ≤ 999)
    (hk : 2 ≤ k) (hkn : k ≤ n)
    (hsupp : ∀ h : ℕ, 0<h → h≤uniformJoinRank n →
      let α := windowAlpha (enumerator n k) n
      max (α h/α (h+1)) (α (h+1)/α h)*exp (-((n:ℝ)/((h:ℝ)+1)^2)) < 1/150) :
    ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-exteriorIntegerSeamLog n) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i) := by
  apply original_ordered_roots_from_windows hn hk hkn
  intro i
  exact original_small_signed_window_of_suppression hn hN hk hkn (Nat.succ_pos i.val) i.isLt
    (hsupp _ (Nat.succ_pos i.val) i.isLt)

#print axioms original_small_row_roots_of_suppression
end RepositoryQuotientAudit
