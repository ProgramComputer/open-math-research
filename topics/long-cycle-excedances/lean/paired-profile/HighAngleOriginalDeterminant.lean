import HighAngleLiteralCosts
import RepositoryFourErrorDeterminant

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Filter Finset Real OpenMathResearch.LongCycleExcedances CycleProbability

/-- At high angles the original consecutive rows have a uniformly positive
sine determinant. The finite analysis uses their literal occupied products. -/
theorem original_high_angle_determinant {k n : ℕ} (hk : 13 ≤ k) (hn : 19*k ≤ n)
    {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) (hC : 0 ≤ cos θ) :
    (1/20:ℝ) < scaledOriginalDeterminant k n θ := by
  let B : ℝ := 71297/912000
  have hS' : 0 < sin θ := by linarith
  have hk' : 2 ≤ k := by omega
  have hkn : k ≤ n := by omega
  have hd := originalProbability_spec hk'
  have hv (M : ℕ) : B ≤ (k:ℝ)/sin θ*(windowDeterminant k n θ (symmetricPoleWindow M)).re := by
    have herr := finite_determinant_against_row hd hk' hkn M hS'
    dsimp only at herr
    have hP := high_angle_principal_part hd hk hn hS (symmetricPoleWindow M)
    have hV := high_angle_far_value (n:=n) hd hk hS (symmetricPoleWindow M)
    have hR := high_angle_regular hd hk hn hS (symmetricPoleWindow M)
    have hJ := high_angle_cutoff_jump hd hk hn hS (symmetricPoleWindow M)
    dsimp only [B]
    linarith only [herr,hP,hV,hR,hJ]
  have hlim := ge_of_tendsto' (original_angular_window_limit (n:=n) hk' hS' hC) hv
  exact (by dsimp only [B]; linarith only [high_angle_scalar_reserve] : (1/20:ℝ) < B).trans_le hlim

#print axioms original_high_angle_determinant
end RepositoryQuotientAudit
