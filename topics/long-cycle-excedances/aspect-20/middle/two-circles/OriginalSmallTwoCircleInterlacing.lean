import OriginalIntermediateTwoCircleInterlacing
import OriginalSmallWideOrderedExterior

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances LongCycles LongCycleFinite Real

/-- Strict consecutive interlacing of the literal lower intermediate rows at
fixed cutoff and aspect at least twenty. -/
theorem original_small_intermediate_aspect20_interlacing {n k : ℕ}
    (hn : 251 ≤ n) (hN : n < 1000) (hk : 8 ≤ k) (ha : 20*k ≤ n) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  let b := smallWideJoinLog n
  have hb : 0 ≤ b := (show 0 ≤ (12/5:ℝ)*sqrt n by positivity).trans
    (small_wide_join_geometry hn).2.2.1.le
  have hr := (small_wide_join_geometry hn).2.2.2.2.le
  have hphase : principalPhaseX n k b < ((uniformJoinRank n:ℝ)+1)*π := by
    have hangle : poleAngle b = smallWideJoinAngle n := by
      rw [poleAngle,show b = smallWideJoinLog n from rfl,small_wide_arctan_join hn]
      ring
    have hγ := principalLogTilt_im_bound (by omega : 7 ≤ k) (small_wide_join_height hn ha).le
    rw [principalPhaseX,hangle]
    exact small_wide_phase_from_imag hn hγ
  exact original_wide_interlacing_of_centered_before_sample hk (by omega) hb hr hphase
    (original_intermediate_wide_centered_of_boundary hn (by omega) hk ha
      (original_intermediate_aspect20_boundary hn (by omega) hk ha))
    (original_small_wide_ordered_exterior hn hN hk (by omega))

#print axioms original_small_intermediate_aspect20_interlacing
end RepositoryQuotientAudit
