import IntermediateScaledTrace
import NumeratorCutoffAdapter
import OriginalWideScaledTraceBoundary

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances Real Finset

open private pole_norm_zero from NumeratorOddPoleMoment

theorem original_row_pole_eq_point (s : ℝ) (l : ℤ) :
    fourierRowPole s l = (⟨s,(2*(l:ℝ)+1)*π⟩:ℂ) := by
  apply Complex.ext <;> simp [fourierRowPole, Complex.mul_re, Complex.mul_im]

theorem original_principal_radius (s : ℝ) :
    ‖fourierRowPole s 0‖ = numeratorRadius s :=
  pole_norm_zero s

private theorem exp_normalized_taylor_eq_contourNumerator {k : ℕ} (hk : 2 ≤ k)
    {s : ℝ} (hs : 0 ≤ s) (w : ℂ) :
    Complex.exp (numeratorTaylor k (numeratorLogSeries s) (w/(numeratorRadius s:ℂ))) =
      contourNumerator k s w := by
  rw [numerator_taylor_eq_original hs, contourNumerator, seriesValue_original_coherentTilt hk]
  have hr : (numeratorRadius s:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (numeratorRadius_pos s).ne'
  have hw : (numeratorRadius s:ℂ)*(w/(numeratorRadius s:ℂ))=w := by field_simp
  rw [hw]
  congr 1
  have hrange : range k = range (k-1+1) := congrArg range (by omega)
  rw [hrange,sum_range_succ']
  simp [cutoffLogCoefficient]

/-- A pointwise bound for the original trace on a circle that meets the
certified distance, amplitude and decay bounds. -/
theorem original_scaled_trace_of_budget {n k : ℕ} (hk : 2 ≤ k)
    {s R δ M B : ℝ} (hs : 0 ≤ s) (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hcap : R ≤ (1+3/(k:ℝ))*numeratorRadius s)
    (hgap : ∀ w : ℂ, ‖w‖ = R → ∀ l : ℤ, δ ≤ ‖w-(⟨s,(2*(l:ℝ)+1)*π⟩:ℂ)‖)
    (hcost : ∑ j ∈ range (k-1), ‖numeratorLogSeries s (j+1)‖*((1+3/(k:ℝ))^(j+1)+1) ≤ M)
    (hbudget : let r := numeratorRadius s
      (r/((π/r)*δ))*exp M*(r/R)^n ≤ B) :
    let p := fourierRowPole s 0
    let r := ‖p‖
    let W := r/(2*‖contourNumerator k s p‖)*(r/R)^n
    ∀ y : ℝ, W*‖originalFourierTrace k s R y‖ ≤ (π/r)*B := by
  intro p r W y
  let ρ := numeratorRadius s
  let c := numeratorLogSeries s
  let w := circleMap 0 R y
  let G := fun v : ℂ => numeratorTaylor k c (v/(ρ:ℂ))
  have hp : ‖p‖ = ρ := original_principal_radius s
  have hρ : 0 < ρ := numeratorRadius_pos s
  have hw : ‖w‖ = R := (norm_circleMap_zero R y).trans (abs_of_pos hR)
  have hnum (v : ℂ) : Complex.exp (G v) = contourNumerator k s v :=
    exp_normalized_taylor_eq_contourNumerator hk hs v
  have hnormalized (v : ℂ) : ‖v/(ρ:ℂ)‖ = ‖v‖/ρ := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
  have hwcap : ‖w/(ρ:ℂ)‖ ≤ 1+3/(k:ℝ) := by
    rw [hnormalized,hw]
    exact (div_le_iff₀ hρ).mpr hcap
  have hpcap : ‖p/(ρ:ℂ)‖ ≤ 1 := by rw [hnormalized,hp,div_self hρ.ne']
  have hcost' :
    ∑ j ∈ range k, ‖c j‖*((1+3/(k:ℝ))^j+1) ≤ M := by
    have hrange : range k = range (k-1+1) := congrArg range (by omega)
    rw [hrange,sum_range_succ']
    simpa [c,numeratorLogSeries] using hcost
  have hdiff : ‖G w-G p‖ ≤ M :=
    (intermediate_normalized_log_difference k c (fun j => ‖c j‖)
      (fun _ _ => le_rfl) hwcap hpcap).trans hcost'
  have htrace := intermediate_scaled_logistic_trace_of_budget hρ hR hδ hδ1 hbudget
    G w p hdiff (hgap w hw)
  rw [hnum w,hnum p] at htrace
  change (‖p‖/(2*‖contourNumerator k s p‖)*(‖p‖/R)^n) *
    ‖originalFourierTrace k s R y‖ ≤ (π/‖p‖)*B
  rw [hp]
  exact htrace

theorem original_scaled_trace_of_circle_budget {n k : ℕ} (hk : 2 ≤ k)
    {s R δ M : ℝ} (hs : 0 ≤ s) (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hcap : R ≤ (1+3/(k:ℝ))*numeratorRadius s)
    (hgap : ∀ w : ℂ, ‖w‖ = R → ∀ l : ℤ, δ ≤ ‖w-(⟨s,(2*(l:ℝ)+1)*π⟩:ℂ)‖)
    (hcost : ∑ j ∈ range (k-1), ‖numeratorLogSeries s (j+1)‖*((1+3/(k:ℝ))^(j+1)+1) ≤ M)
    (hbudget : let r := numeratorRadius s
      (2*r/((π/r)*δ))*exp M*(r/R)^n ≤ exp (-5)) :
    let p := fourierRowPole s 0
    let r := ‖p‖
    let W := r/(2*‖contourNumerator k s p‖)*(r/R)^n
    ∀ y : ℝ, W*‖originalFourierTrace k s R y‖ ≤ (π/r)/100 := by
  intro p r W y
  have hr : 0 < numeratorRadius s := numeratorRadius_pos s
  have hradial :
    (numeratorRadius s/((π/numeratorRadius s)*δ))*exp M*(numeratorRadius s/R)^n ≤ exp (-5) := by
    apply le_trans _ hbudget
    have hc : numeratorRadius s/((π/numeratorRadius s)*δ) ≤ 2*numeratorRadius s/((π/numeratorRadius s)*δ) :=
      div_le_div_of_nonneg_right (by linarith only [hr]) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (exp_pos _).le) (by positivity)
  have h := original_scaled_trace_of_budget hk hs hR hδ hδ1 hcap hgap hcost hradial y
  exact h.trans ((mul_le_mul_of_nonneg_left intermediate_exp_neg_five_lt.le
    (div_nonneg pi_pos.le (by positivity))).trans_eq (by ring))

#print axioms original_principal_radius
#print axioms original_row_pole_eq_point
#print axioms original_scaled_trace_of_budget
#print axioms original_scaled_trace_of_circle_budget
end RepositoryQuotientAudit
