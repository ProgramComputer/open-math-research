import OriginalCenteredProjection
import UnshiftedPhase

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real LongCycles LongCycleBounds OpenMathResearch.LongCycleExcedances

/-- Centered errors of the actual principal pole, with a quantitative
bound on its phase shift, certify the unweighted sine determinant. -/
theorem original_determinant_of_principal_errors {k n : ℕ} {θ z b₀ b₁ : ℝ}
    (hk : 2 ≤ k) (hθ : 0 < θ) (hhalf : θ < π/2) :
    let s := (π/sin θ)*cos θ
    let r := ‖coherentPole s 0‖
    let U := highAngleAmplitude k s
    let a := highAnglePrincipal n k s/(U:ℂ)
    let Y := fun m : ℕ => r^(m+1)/(2*U) *
      ((enumerator m k).eval (-exp (-s))/((1+exp (-s))^(m+1)*m.factorial))
    |Y n-a.re| ≤ b₀ →
    |Y (n+1)-(s/r)*Y n-(π/r)*a.im| ≤ b₁*(π/r) →
    π/s+|(principalLogTilt k s).im| ≤ z →
    0 < 1-z^2/2 →
    b₀^2+b₁^2 < (1-z^2/2)^2 →
    0 < scaledOriginalDeterminant k n θ := by
  intro s r U a Y h₀ h₁ ht hc hb
  have hsin := sin_pos_of_pos_of_lt_pi hθ (by linarith only [hhalf,pi_pos])
  have readout := original_middle_phase_readout (n:=n) hk s
  change a.re=cos (principalPhaseX n k s) ∧ a.im= -sin (principalPhaseX n k s) at readout
  obtain ⟨_,hrad,_⟩ := unshifted_coordinate hθ hhalf
  change r=π/sin θ at hrad
  have hr : 0 < r := hrad.trans_gt (div_pos pi_pos hsin)
  have hcos : s/r=cos θ := by
    change (π/sin θ)*cos θ/r=cos θ
    rw [←hrad]
    field_simp [hr.ne']
  have hsin' : π/r=sin θ := by rw [hrad]; field_simp [pi_ne_zero,hsin.ne']
  rw [readout.1] at h₀
  rw [hcos,hsin',readout.2,mul_neg,sub_neg_eq_add] at h₁
  have hd : |(Y (n+1)-cos θ*Y n)/sin θ+sin (principalPhaseX n k s)| ≤ b₁ := by
    have e : (Y (n+1)-cos θ*Y n)/sin θ+sin (principalPhaseX n k s)=
        (Y (n+1)-cos θ*Y n+sin θ*sin (principalPhaseX n k s))/sin θ := by
      field_simp [hsin.ne']
    rw [e,abs_div,abs_of_pos hsin]
    exact (div_le_iff₀ hsin).mpr h₁
  have hcl := unshifted_phase_cos_lower (n:=n) hθ hhalf ht
  have hU := highAngleAmplitude_pos hk s
  apply original_determinant_of_centered_errors (by omega) hsin hU
    (phi:=principalPhaseX n k s) (b₀:=b₀) (b₁:=b₁)
  · simpa only [Y,hrad] using h₀
  · simpa only [Y,hrad] using hd
  · exact hc.trans_le hcl
  · exact hb.trans_le (pow_le_pow_left₀ hc.le hcl 2)

#print axioms original_determinant_of_principal_errors
end RepositoryQuotientAudit
