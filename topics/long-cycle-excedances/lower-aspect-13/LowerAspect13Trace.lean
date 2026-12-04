import LowerAspect13ActualLog
import OriginalIntermediateTwoCircleTrace
import RationalAmplitudeRadial

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances OpenMathResearch.LongCycleExcedances.RationalAmplitude
open Real Finset

open private exp_normalized_taylor_eq_contourNumerator from OriginalIntermediateTwoCircleTrace

def contourLogCost (loss : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  min (radialAmplitudeCost k (fun j => ‖numeratorLogSeries s j‖)) (harmonicLogCost loss k s)

abbrev lowerAspect13LogCost := contourLogCost 9

private theorem scaled_trace_of_radial_cost {n k : ℕ} (hk : 2 ≤ k) {loss : ℚ}
    (hLoss : radialHarmonicCost k ≤ loss)
    {s R δ B : ℝ} (hs : 0 ≤ s) (hR : 0 < R)
    (hlo : numeratorRadius s ≤ R) (hhi : R ≤ (1+3/(k:ℝ))*numeratorRadius s)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hgap : ∀ w : ℂ, ‖w‖=R → ∀ l : ℤ, δ ≤ ‖w-(⟨s,(2*(l:ℝ)+1)*π⟩:ℂ)‖)
    (hB : let r := numeratorRadius s
      (r/((π/r)*δ))*exp (contourLogCost (loss:ℝ) k s)*(r/R)^n ≤ B) :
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
  have hw : ‖w‖ = R := (norm_circleMap_zero R y).trans (abs_of_pos hR)
  have hnum (v : ℂ) : Complex.exp (G v) = T v :=
    exp_normalized_taylor_eq_contourNumerator hk hs v
  have hnorm (v : ℂ) : ‖v/(ρ:ℂ)‖ = ‖v‖/ρ := by
    rw [norm_div,Complex.norm_of_nonneg hρ.le]
  have hwcap : ‖w/(ρ:ℂ)‖ ≤ 1+3/(k:ℝ) := by
    rw [hnorm,hw]
    exact (div_le_iff₀ hρ).mpr hhi
  have hpcap : ‖p/(ρ:ℂ)‖ ≤ 1 := by rw [hnorm,show ‖p‖=ρ from hp,div_self hρ.ne']
  have hcost : (G w-G p).re ≤ contourLogCost (loss:ℝ) k s := by
    unfold contourLogCost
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
    · exact actual_log_bound_of_radial_cost hk hLoss hs (hw.symm ▸ hlo) (hw.symm ▸ hhi)
  have htrace := intermediate_scaled_logistic_trace_of_re_budget hρ hR hδ hδ₁ hB
    G w p hcost (hgap w hw)
  rw [hnum w,hnum p] at htrace
  change (r/(2*‖T p‖)*(r/R)^n)*‖T w/(1+Complex.exp (w-s))‖ ≤ (π/r)*B
  rw [hp]
  exact htrace

/-- The uniform lower-size circle budget supplies both literal Fourier
boundary errors with the same radius and original principal normalization. -/
theorem contour_boundary_of_variable_budget {n k : ℕ} {s margin cap : ℝ} {loss : ℚ}
    (hk : 2 ≤ k) (hLoss : radialHarmonicCost k ≤ loss) (hs : 0 ≤ s)
    (budget : TwoCircleBudgetAt n k 2 s (numeratorRadius s)
      (contourLogCost (loss:ℝ) k s) margin) (hc : exp (-margin) < cap) :
    ∃ R : ℝ, ‖fourierRowPole s 0‖ < R ∧
      R ≤ (1+3/(k:ℝ))*‖fourierRowPole s 0‖ ∧
      (∀ l : ℤ, ‖fourierRowPole s l‖ ≠ R) ∧
      OriginalFourierBoundaryCaps n k s R cap (2*cap) := by
  obtain ⟨R,δ,hlo,hhi,hδ,hδ₁,hgap,hbudget⟩ := budget
  have hreg (l : ℤ) : ‖fourierRowPole s l‖ ≠ R := by
    intro h
    have he := hgap (fourierRowPole s l) h l
    rw [←original_row_pole_eq_point s l,sub_self,norm_zero] at he
    exact (not_le_of_gt hδ) he
  have hr := numeratorRadius_pos s
  have hi : ‖fourierRowPole s 0‖ < R := by rwa [original_principal_radius]
  have hi' : R ≤ (1+3/(k:ℝ))*‖fourierRowPole s 0‖ := by rwa [original_principal_radius]
  have hbudget' : (numeratorRadius s/((π/numeratorRadius s)*δ))*exp (contourLogCost (loss:ℝ) k s)*
      (numeratorRadius s/R)^n ≤ exp (-margin) := by
    norm_num only [Rat.cast_div,Rat.cast_ofNat,Nat.cast_ofNat] at hbudget
    rw [show (2*numeratorRadius s/((π/numeratorRadius s)*δ))/2 =
      numeratorRadius s/((π/numeratorRadius s)*δ) by ring] at hbudget
    exact hbudget.le
  refine ⟨R,hi,hi',hreg,?_⟩
  apply original_fourier_boundary_caps_of_scaled_trace hk hs hi.le
    (exp_pos (-margin)).le hc (by linarith only [hc])
  exact scaled_trace_of_radial_cost hk hLoss hs (hr.trans hlo) hlo.le hhi
    hδ (hδ₁.trans (by norm_num)) hgap hbudget'

theorem contour_boundary_of_budget {n k : ℕ} {s : ℝ} {loss : ℚ}
    (hk : 2 ≤ k) (hLoss : radialHarmonicCost k ≤ loss) (hs : 0 ≤ s)
    (budget : TwoCircleBudgetAt n k 2 s (numeratorRadius s)
      (contourLogCost (loss:ℝ) k s) (13/8)) :
    ∃ R : ℝ, ‖fourierRowPole s 0‖ < R ∧
      R ≤ (1+3/(k:ℝ))*‖fourierRowPole s 0‖ ∧
      (∀ l : ℤ, ‖fourierRowPole s l‖ ≠ R) ∧
      OriginalFourierBoundaryCaps n k s R (1/5) (2/5) := by
  have hc : exp (-(13/8:ℝ)) < 1/5 := by
    have he := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 13/8) 7
    have he' : (5:ℝ) < exp (13/8) := by
      norm_num [sum_range_succ,Nat.factorial] at he
      linarith only [he]
    rw [exp_neg,←one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he'
  simpa only [show (2:ℝ)*(1/5)=2/5 by norm_num] using
    contour_boundary_of_variable_budget hk hLoss hs budget hc

theorem lower_aspect13_boundary_of_budget {n k : ℕ} {s : ℝ}
    (hk : 13 ≤ k) (hK : k ≤ 76) (hs : 0 ≤ s)
    (budget : TwoCircleBudgetAt n k 2 s (numeratorRadius s)
      (lowerAspect13LogCost k s) (13/8)) :
    ∃ R : ℝ, ‖fourierRowPole s 0‖ < R ∧
      R ≤ (1+3/(k:ℝ))*‖fourierRowPole s 0‖ ∧
      (∀ l : ℤ, ‖fourierRowPole s l‖ ≠ R) ∧
      OriginalFourierBoundaryCaps n k s R (1/5) (2/5) :=
  contour_boundary_of_budget (by omega) (lower_aspect13_radial_harmonic hk hK) hs
    (by simpa only [Rat.cast_ofNat] using budget)

#print axioms contour_boundary_of_variable_budget
#print axioms contour_boundary_of_budget
#print axioms lower_aspect13_boundary_of_budget
end RepositoryQuotientAudit
