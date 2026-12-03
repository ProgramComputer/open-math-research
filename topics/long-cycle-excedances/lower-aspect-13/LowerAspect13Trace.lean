import LowerAspect13ActualLog
import OriginalIntermediateTwoCircleTrace
import RationalAmplitudeRadial

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances OpenMathResearch.LongCycleExcedances.RationalAmplitude
open Real Finset

open private exp_normalized_taylor_eq_contourNumerator from OriginalIntermediateTwoCircleTrace

def lowerAspect13LogCost (k : ℕ) (s : ℝ) : ℝ :=
  min (radialAmplitudeCost k (fun j => ‖numeratorLogSeries s j‖)) (lowerHarmonicLogCost k s)

private theorem lower_aspect13_scaled_trace {n k : ℕ} (hk : 13 ≤ k) (hK : k ≤ 76)
    {s R δ B : ℝ} (hs : 0 ≤ s) (hR : 0 < R)
    (hlo : numeratorRadius s ≤ R) (hhi : R ≤ (1+3/(k:ℝ))*numeratorRadius s)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hgap : ∀ w : ℂ, ‖w‖=R → ∀ l : ℤ, δ ≤ ‖w-(⟨s,(2*(l:ℝ)+1)*π⟩:ℂ)‖)
    (hB : let r := numeratorRadius s
      (r/((π/r)*δ))*exp (lowerAspect13LogCost k s)*(r/R)^n ≤ B) :
    let p := fourierRowPole s 0
    let r := ‖p‖
    let T := contourNumerator k s
    let W := r/(2*‖T p‖)*(r/R)^n
    ∀ y, W*‖originalFourierTrace k s R y‖ ≤ (π/r)*B := by
  intro p r T W y
  let ρ := numeratorRadius s
  let w := circleMap 0 R y
  let G := fun v : ℂ => numeratorTaylor k (numeratorLogSeries s) (v/(ρ:ℂ))
  have hρ : 0 < ρ := numeratorRadius_pos s
  have hp : r = ρ := original_principal_radius s
  have hr : 0 < r := hp.symm ▸ hρ
  have hw : ‖w‖ = R := (norm_circleMap_zero R y).trans (abs_of_pos hR)
  have hnum (v : ℂ) : Complex.exp (G v) = T v :=
    exp_normalized_taylor_eq_contourNumerator (by omega) hs v
  have hnorm (v : ℂ) : ‖v/(ρ:ℂ)‖ = ‖v‖/ρ := by
    rw [norm_div,Complex.norm_of_nonneg hρ.le]
  have hwcap : ‖w/(ρ:ℂ)‖ ≤ 1+3/(k:ℝ) := by
    rw [hnorm,hw]
    exact (div_le_iff₀ hρ).mpr hhi
  have hpcap : ‖p/(ρ:ℂ)‖ ≤ 1 := by rw [hnorm,show ‖p‖=ρ from hp,div_self hρ.ne']
  have hcost : (G w-G p).re ≤ lowerAspect13LogCost k s := by
    unfold lowerAspect13LogCost
    refine le_min ((Complex.re_le_norm _).trans ?_) ?_
    · let c := numeratorLogSeries s
      have hh := intermediate_normalized_log_difference k c (fun j => ‖c j‖)
        (fun _ _ => le_rfl) hwcap hpcap
      have hc : (∑ j ∈ range k, ‖c j‖*((1+3/(k:ℝ))^j+1)) =
          radialAmplitudeCost k (fun j => ‖numeratorLogSeries s j‖) := by
        have hrange : range k = range (k-1+1) := congrArg range (by omega)
        rw [hrange,sum_range_succ']
        simp [c,numeratorLogSeries,radialAmplitudeCost]
      simpa only [G,numeratorTaylor,hc] using hh
    · exact lower_aspect13_actual_log_bound hk hK hs (hw.symm ▸ hlo) (hw.symm ▸ hhi)
  have hden := odd_logistic_denominator_gap (w-s) hδ.le (fun l => by
    have he : (s:ℂ)+(2*(l:ℂ)+1)*π*Complex.I = (⟨s,(2*(l:ℝ)+1)*π⟩:ℂ) :=
      original_row_pole_eq_point s l
    rw [sub_sub,he]
    exact hgap w hw l)
  have hden' : δ/2 ≤ ‖1+Complex.exp (w-s)‖ := (div_le_div_of_nonneg_left hδ.le
    (by linarith) (by linarith : 1+δ≤2)).trans hden
  have hamplitude : ‖T w‖ ≤ exp (lowerAspect13LogCost k s)*‖T p‖ := by
    rw [←hnum w,←hnum p,Complex.norm_exp,Complex.norm_exp,←Real.exp_add]
    apply exp_le_exp.mpr
    rw [Complex.sub_re] at hcost
    linarith only [hcost]
  have hvalue : ‖originalFourierTrace k s R y‖ ≤
      (2/δ)*exp (lowerAspect13LogCost k s)*‖T p‖ := by
    change ‖T w/(1+Complex.exp (w-s))‖ ≤ _
    rw [norm_div]
    apply (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity : (0:ℝ)<δ/2) hden').trans
    apply (div_le_iff₀ (by positivity : (0:ℝ)<δ/2)).mpr
    exact hamplitude.trans_eq (by field_simp)
  have hU : 0 < ‖T p‖ := by rw [←hnum p,Complex.norm_exp]; positivity
  have hh := mul_le_mul_of_nonneg_left hvalue (show 0 ≤ W by dsimp only [W]; positivity)
  have heq : W*((2/δ)*exp (lowerAspect13LogCost k s)*‖T p‖) =
      (π/r)*((r/((π/r)*δ))*exp (lowerAspect13LogCost k s)*(r/R)^n) := by
    dsimp only [W]
    field_simp [hδ.ne',hU.ne',pi_ne_zero,hr.ne']; ring
  rw [heq,hp] at hh
  rw [hp]
  exact hh.trans (mul_le_mul_of_nonneg_left hB (by positivity))

/-- The uniform lower-size circle budget supplies both literal Fourier
boundary errors with the same radius and original principal normalization. -/
theorem lower_aspect13_boundary_of_budget {n k : ℕ} {s : ℝ}
    (hk : 13 ≤ k) (hK : k ≤ 76) (hs : 0 ≤ s)
    (budget : TwoCircleBudgetAt n k 2 s (numeratorRadius s)
      (lowerAspect13LogCost k s) (13/8)) :
    ∃ R : ℝ, ‖fourierRowPole s 0‖ < R ∧
      R ≤ (1+3/(k:ℝ))*‖fourierRowPole s 0‖ ∧
      (∀ l : ℤ, ‖fourierRowPole s l‖ ≠ R) ∧
      OriginalFourierBoundaryCaps n k s R (1/5) (2/5) := by
  obtain ⟨R,δ,hlo,hhi,hδ,hδ₁,hgap,hbudget⟩ := budget
  have hreg (l : ℤ) : ‖fourierRowPole s l‖ ≠ R := by
    intro h
    have he := hgap (fourierRowPole s l) h l
    rw [←original_row_pole_eq_point s l,sub_self,norm_zero] at he
    exact (not_le_of_gt hδ) he
  have hr := numeratorRadius_pos s
  have hi : ‖fourierRowPole s 0‖ < R := by rwa [original_principal_radius]
  have hi' : R ≤ (1+3/(k:ℝ))*‖fourierRowPole s 0‖ := by rwa [original_principal_radius]
  have hc : exp (-(13/8:ℝ)) < 1/5 := by
    have he := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 13/8) 7
    have he' : (5:ℝ) < exp (13/8) := by
      norm_num [sum_range_succ,Nat.factorial] at he
      linarith only [he]
    rw [exp_neg,←one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he'
  have hbudget' : (numeratorRadius s/((π/numeratorRadius s)*δ))*exp (lowerAspect13LogCost k s)*
      (numeratorRadius s/R)^n ≤ exp (-(13/8:ℝ)) := by
    norm_num only [Rat.cast_div,Rat.cast_ofNat,Nat.cast_ofNat] at hbudget
    rw [show (2*numeratorRadius s/((π/numeratorRadius s)*δ))/2 =
      numeratorRadius s/((π/numeratorRadius s)*δ) by ring] at hbudget
    exact hbudget.le
  refine ⟨R,hi,hi',hreg,?_⟩
  apply original_fourier_boundary_caps_of_scaled_trace (by omega) hs hi.le
    (exp_pos (-(13/8:ℝ))).le hc (by linarith only [hc])
  exact lower_aspect13_scaled_trace hk hK hs (hr.trans hlo) hlo.le hhi
    hδ (hδ₁.trans (by norm_num)) hgap hbudget'

#print axioms lower_aspect13_boundary_of_budget
end RepositoryQuotientAudit
