import RepositoryMiddleCells
import RepositoryPoleTransport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real OpenMathResearch.LongCycleExcedances
open private principal_coherentPole_sq from RepositoryPoleTransport

/-- The residue angle at the coordinate of an angular determinant is exactly
its original, unshifted angle, throughout the open positive quadrant. -/
theorem unshifted_coordinate {θ : ℝ} (hθ : 0 < θ) (hhalf : θ < π/2) :
    let r := π/sin θ
    let s := r*cos θ
    poleAngle s=θ ∧ ‖coherentPole s 0‖=r ∧ θ ≤ π/s := by
  intro r s
  have hsin := sin_pos_of_pos_of_lt_pi hθ (by linarith only [hhalf,pi_pos])
  have hcos := cos_pos_of_mem_Ioo (show θ ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [hθ,pi_pos],hhalf⟩)
  have hr : 0 < r := div_pos pi_pos hsin
  have htan : s/π = tan (π/2-θ) := by
    rw [tan_eq_sin_div_cos,sin_pi_div_two_sub,cos_pi_div_two_sub]
    dsimp only [s,r]
    field_simp [pi_ne_zero,hsin.ne']
  have hangle : poleAngle s=θ := by
    rw [poleAngle,htan,arctan_tan (by linarith only [hhalf,pi_pos]) (by linarith only [hθ])]
    ring
  have hprod : r*sin θ=π := by dsimp only [r]; field_simp [hsin.ne']
  have hr₂ : r^2=s^2+π^2 := by
    rw [←hprod]
    dsimp only [s]
    nlinarith only [show r^2*sin θ^2+r^2*cos θ^2=r^2 by rw [←mul_add,sin_sq_add_cos_sq,mul_one]]
  have hnorm := principal_coherentPole_sq s
  have hradius : ‖coherentPole s 0‖=r := by
    nlinarith only [hr₂,hnorm,hr,norm_nonneg (coherentPole s 0)]
  have hratio : tan θ=π/s := by
    rw [tan_eq_sin_div_cos]
    dsimp only [s,r]
    field_simp [pi_ne_zero,hcos.ne',hsin.ne']
  exact ⟨hangle,hradius,(le_tan hθ.le hhalf).trans_eq hratio⟩

/-- A rational enclosure for the principal logarithm and angle provides the
cosine margin needed by the unshifted determinant. -/
theorem unshifted_phase_cos_lower {k n : ℕ} {θ z : ℝ} (hθ : 0 < θ) (hhalf : θ < π/2) :
    let s := (π/sin θ)*cos θ
    π/s+|(principalLogTilt k s).im| ≤ z →
    1-z^2/2 ≤ cos ((n:ℝ)*θ-principalPhaseX n k s) := by
  intro s hz
  obtain ⟨ha,_,hsm⟩ := unshifted_coordinate hθ hhalf
  change poleAngle s=θ at ha
  change θ ≤ π/s at hsm
  have id : (n:ℝ)*θ-principalPhaseX n k s = (principalLogTilt k s).im-θ := by
    rw [principalPhaseX,ha]
    ring
  have hb : |(principalLogTilt k s).im-θ| ≤ z := by
    have ht := abs_sub ((principalLogTilt k s).im) θ
    rw [abs_of_pos hθ] at ht
    linarith only [ht,hsm,hz]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hsq
  rw [id]
  exact (show 1-z^2/2 ≤ 1-((principalLogTilt k s).im-θ)^2/2 by linarith only [hsq]).trans
    one_sub_sq_div_two_le_cos

#print axioms unshifted_coordinate
#print axioms unshifted_phase_cos_lower
end RepositoryQuotientAudit
