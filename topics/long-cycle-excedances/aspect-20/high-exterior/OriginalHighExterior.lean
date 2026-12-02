import HighAspectIncrements
import HighAspectFarColor
import HighAspectPhaseCap
import OriginalSignedWindow
import OrderedWindowSample

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real LongCycles OpenMathResearch.LongCycleExcedances

/-- At aspect at least twenty the exterior witnesses of the original
adjacent permutations precede the fractional-phase entrance. -/
theorem original_high_aspect_ordered_exterior {n k : ℕ} (hn : 1000≤n) (hN : n<10000)
    (hk : 2≤k) (haspect : 20*k≤n) :
    ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-uniformJoinLog n) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i) := by
  have hkn : k≤n := by omega
  apply original_ordered_roots_before_sample (by omega) hk hkn
    (original_window_before_fractional_phase hn hk hkn)
  intro i
  let h := i.val+1
  have hh : 0<h := Nat.succ_pos i.val
  have hH : h≤uniformJoinRank n := i.isLt
  apply original_signed_window_of_increment_bounds (by omega) hk hkn hh hH
  · intro p q hp hq mesh center
    have near := original_high_aspect_relative_step hn hN hk haspect hp hq mesh center
    exact ⟨near.1,near.2.trans (by norm_num),fun _ _ => near.2⟩
  · intro j hj
    exact (original_high_aspect_far_color_ratios hn (by omega) hk haspect hH hj).2.2.2.2
  · exact original_large_row_factor_five_suppression hn hk hkn hh hH

#check @original_high_aspect_ordered_exterior
#print axioms original_high_aspect_ordered_exterior
end RepositoryQuotientAudit
