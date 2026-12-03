import LowerAspect13PhaseScalars
import IntermediateMinorChord
import IntermediateMinorDensity
import RepositoryPoleTransport
import SmallWideJoinAngle
import MiddleAssembly

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances Real Finset Set

open private summed_mode_distance from IntermediateMinorChord
open private poisson_peak_stirling from IntermediateMinorDensity
open private verticalArgument_odd_pole principal_coherentPole_sq from RepositoryPoleTransport

/-- The difference of the actual logarithms at the two conjugate principal
poles controls the imaginary part at the positive pole. -/
theorem principal_tilt_im_le_gamma_mesh {k : ℕ} {s C : ℝ} (hs : 0 < s)
    (hpower : (‖coherentPole s 0‖/s)^(k-1) ≤ C) :
    |(principalLogTilt k s).im| ≤
      π*C*(∑' i : ℕ, poissonTerm (k-1) (s*(i+1:ℕ))) := by
  let m := k-1
  let r := ‖coherentPole s 0‖
  let t : ℂ := ((-exp (-s):ℝ):ℂ)
  let g (j : ℕ) : ℂ := (cutoffLogCoefficient k (-exp (-s)) j : ℂ)
  have hc : coherentPole s (-1) = (starRingEnd ℂ) (coherentPole s 0) := by
    simpa using coherentPole_conj s 0
  have hL : verticalArgument s (-π) = coherentPole s (-1) := by
    have he := verticalArgument_odd_pole s (-1)
    norm_num at he
    exact he
  have hU : verticalArgument s π = coherentPole s 0 := by
    simpa only [Int.cast_zero,mul_zero,zero_add,one_mul] using verticalArgument_odd_pole s 0
  have hpow : r^m ≤ s^m*C := by
    rw [div_pow] at hpower
    simpa only [m,r,mul_comm] using (div_le_iff₀ (pow_pos hs _)).mp hpower
  have hseg (v : ℝ) (hv : v ∈ Icc (-π) π) : ‖verticalArgument s v‖^m ≤ s^m*C :=
    (pow_le_pow_left₀ (norm_nonneg _)
      (segment_in_radius (by rw [hL,hc,Complex.norm_conj]) (by rw [hU]) v hv)
      _).trans hpow
  have hcoeff (j : ℕ) (hj : j ∈ range m) :
      HasSum (fun i : ℕ => t^(i+1)*((i+1:ℕ):ℂ)^j)
        (-g (j+1)*((j+1).factorial:ℂ)) := by
    have hjk : j+1 < k := by
      have := mem_range.mp hj
      dsimp only [m] at this
      omega
    have h := cutoffLogCoefficient_hasSum (d := j+1) (Nat.succ_pos j) hjk hs
    rw [show j+1-1 = j by omega] at h
    exact h
  have hd := log_difference_from_modes m g s (-π) π t
    (hU.symm ▸ coherentPole_exp_neg s 0) (hL.symm ▸ coherentPole_exp_neg s (-1)) hcoeff
  have hdist := summed_mode_distance hs (by linarith only [pi_pos] : -π ≤ π) hseg
  rw [←norm_neg,←hd,hL,hU] at hdist
  change ‖actualLogTiltAt k s (coherentPole s 0)-actualLogTiltAt k s (coherentPole s (-1))‖ ≤ _
    at hdist
  have hconj : actualLogTiltAt k s (coherentPole s (-1)) =
      (starRingEnd ℂ) (principalLogTilt k s) := by
    rw [hc,←actualLogTiltAt_principal]
    exact conjugate_logPolyAt (k-1) (cutoffLogCoefficient k (-exp (-s))) _
  rw [hconj,actualLogTiltAt_principal] at hdist
  have him := (Complex.abs_im_le_norm _).trans hdist
  rw [Complex.sub_im,Complex.conj_im,sub_neg_eq_add,←two_mul,abs_mul,abs_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)] at him
  dsimp only [m] at him
  linarith only [him]

/-- The principal phase starts before the first required middle cell for
the lower-size aspect-thirteen contour. -/
theorem original_lower_aspect13_join_phase {n k : ℕ} (hn : 251 ≤ n) (hk : 13 ≤ k)
    (ha : 13*k ≤ n) :
    principalPhaseX n k (smallWideJoinLog n) < ((uniformJoinRank n:ℝ)+1)*π := by
  let s := smallWideJoinLog n
  have hs := (small_wide_join_geometry hn).2.2.1
  have hs₀ : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hp := lower_aspect13_radius_power ha hs (norm_nonneg (coherentPole s 0))
    (principal_coherentPole_sq s)
  have hD := gamma_mesh_peak (show 1 ≤ k-1 by omega) hs₀
  simp only [Nat.cast_add_one] at hD
  have hm := hD.trans (add_le_add (le_refl _) (poisson_peak_stirling (show 0 < k-1 by omega)))
  have hmesh : (∑' i : ℕ, poissonTerm (k-1) (s*(i+1:ℕ))) ≤ 1/s+2/(5*√((k-1:ℕ):ℝ)) := by
    simpa only [Nat.cast_add_one] using hm
  have him := (principal_tilt_im_le_gamma_mesh hs₀ hp).trans_lt (lower_aspect13_phase_mesh hn hk hs hmesh)
  have hangle : poleAngle s = smallWideJoinAngle n := by
    rw [poleAngle,show s = smallWideJoinLog n from rfl,small_wide_arctan_join hn]
    ring
  change principalPhaseX n k s < _
  rw [principalPhaseX,hangle]
  exact small_wide_phase_from_imag hn him

#print axioms principal_tilt_im_le_gamma_mesh
#print axioms original_lower_aspect13_join_phase
end RepositoryQuotientAudit
