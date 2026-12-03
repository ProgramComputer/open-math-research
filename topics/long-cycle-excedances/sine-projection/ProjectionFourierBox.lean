import OriginalFourierSineDeterminant
import ProjectionPartition
import ProjectionNumericCap
import CompanionRadial
import MidAspectContour

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real OpenMathResearch.LongCycleExcedances OpenMathResearch.IntermediateMinorPoles
open OpenMathResearch.LongCycleExcedances.RationalAmplitude

open private minor_caps_for_box_at from LowerAspect13MinorSums
open private principal_coherentPole_sq from RepositoryPoleTransport

/-- Common contour with the variable logarithmic margin certified on this box. -/
def ProjectionBox.Boundary (b : ProjectionBox) (aspect : ℕ) (margin : ℚ) : Prop :=
  ∀ {k n : ℕ} {s : ℝ}, b.Contains n k s → aspect*k ≤ n → 0 ≤ s →
    1 ≤ (n:ℝ)*(π/numeratorRadius s)^2 →
    TwoCircleBudgetAt n k 2 s (numeratorRadius s) (contourLogCost ((183/20:ℚ):ℝ) k s) (margin:ℝ)

/-- Project the boundary and minor residue budgets at the very same radius. -/
theorem projection_fourier_box {b : ProjectionBox} {m : Box} {aspect : ℕ} {margin cap z : ℚ}
    (hK : 72 ≤ b.kLo ∧ b.kHi ≤ 148) (ha : aspect+1 ≤ 18) (hl : 0 < b.s2Lo)
    (hm : m.Admissible) (hmK : m.kLo = b.kLo ∧ m.kHi = b.kHi)
    (hmS : 2*m.lo ≤ b.s2Lo ∧ b.s2Hi ≤ 2*m.hi)
    (hcheck : Box.checksAt b.first aspect 4 m = true)
    (hh : 0 ≤ margin ∧ 1/(1+Box.lowerTaylor margin) < cap)
    (hz : projectionPhase b.kLo b.kHi b.s2Lo ≤ z)
    (hbudget : 0 < 1-z^2/2 ∧
      (m.sumMinorCapsAt b.first aspect 4+cap)^2+
        (m.sumWeightedMinorCapsAt b.first aspect 4+2*cap)^2 < (1-z^2/2)^2)
    (hboundary : b.Boundary aspect margin) : b.Sound aspect := by
  intro n k θ hlow hhigh hθ hhalf _ hload hbox
  let s := (π/sin θ)*cos θ
  have hb : b.Contains n k s := hbox
  obtain ⟨hn,_,hkLo,hkHi,hslo,hshi⟩ := hb
  have hs : 0 < s := (div_pos (Nat.cast_pos.mpr hl) (by norm_num : (0:ℝ)<2)).trans_le hslo
  have hhalf' : θ < π/2 := hhalf.lt_of_ne (by
    intro he
    have hzero : s = 0 := by simp [s,he]
    exact hs.ne' hzero)
  have hk : 72 ≤ k := hK.1.trans hkLo
  have hK' : k ≤ 148 := hkHi.trans hK.2
  have hsin := sin_pos_of_pos_of_lt_pi hθ (by linarith only [hhalf',pi_pos])
  obtain ⟨_,hpn,_⟩ := unshifted_coordinate hθ hhalf'
  change ‖coherentPole s 0‖=π/sin θ at hpn
  have hr : ‖fourierRowPole s 0‖=π/sin θ := hpn
  have hrad : numeratorRadius s = π/sin θ := (original_principal_radius s).symm.trans hr
  have hpr : π/numeratorRadius s = sin θ := by rw [hrad]; field_simp [pi_ne_zero,hsin.ne']
  have hphase : 1 ≤ (n:ℝ)*(π/numeratorRadius s)^2 := by rw [hpr]; linarith only [hload]
  have hboundary' := hboundary hbox hlow hs.le hphase
  obtain ⟨R,hrlo,hrhi,regular,boundary⟩ := contour_boundary_of_variable_budget
    (by omega : 2 ≤ k) (companion_radial_harmonic hk hK') hs.le hboundary' (projection_exp_cap hh.1 hh.2)
  have hsize : n ≤ 18*k := hhigh.le.trans (Nat.mul_le_mul_right k ha)
  have hms : m.Contains k s := by
    have low : 2*(m.lo:ℝ) ≤ b.s2Lo := by exact_mod_cast hmS.1
    have high : (b.s2Hi:ℝ) ≤ 2*(m.hi:ℝ) := by exact_mod_cast hmS.2
    exact ⟨by simpa only [hmK.1] using hkLo,by simpa only [hmK.2] using hkHi,by linarith only [low,hslo],by linarith only [high,hshi]⟩
  have hphase' : 1 ≤ (n:ℝ)*(π/‖fourierRowPole s 0‖)^2 := by rwa [original_principal_radius]
  have minor := minor_caps_for_box_at hn hlow (original_mid_aspect_minor_label (by omega : 18 ≤ k) hsize)
    hs hm hms hcheck hrhi hphase'
  have hp := projection_phase_le (a:=b.kLo) (b:=b.kHi) (by omega : 2 ≤ b.kLo) hkLo hkHi hl
    hslo (norm_nonneg _) (principal_coherentPole_sq s)
    (fun _ h => principal_tilt_im_le_gamma_mesh hs h)
  have ht := hp.trans ((Rat.cast_le (K:=ℝ)).mpr hz)
  have hc := (Rat.cast_lt (K:=ℝ)).mpr hbudget.1
  have hj := (Rat.cast_lt (K:=ℝ)).mpr hbudget.2
  push_cast at hc hj
  exact original_fourier_sine_determinant (by omega : 2 ≤ k) hθ hhalf'
    (z:=(z:ℝ)) ((norm_nonneg _).trans_lt hrlo) hrlo regular boundary minor ht hc hj

#print axioms projection_fourier_box
end RepositoryQuotientAudit
