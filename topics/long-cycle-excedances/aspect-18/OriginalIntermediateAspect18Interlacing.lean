import Aspect18OriginalMinorSums
import IntermediateAspect18Contour
import Aspect18AllHeights
import RationalAmplitudeActualFrequency

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances LongCycles LongCycleFinite Real
open OpenMathResearch.LongCycleExcedances.RationalAmplitude

private theorem exp_aspect18_margin_lt : exp (-(17/8:ℝ)) < 1/8 := by
  have h : (8:ℝ) < exp (17/8) := by
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (show (0:ℝ) ≤ 17/8 by norm_num) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [exp_neg]
  simpa only [one_div] using one_div_lt_one_div_of_lt (by norm_num) h

theorem original_intermediate_aspect18_boundary {n k : ℕ}
    (hn : 1000 ≤ n) (hN : n < 10000) (hk : 50 ≤ k) (hK : k ≤ 454) (ha : 18*k ≤ n)
    (s : ℝ) (hs : 0 ≤ s) : IntermediateAspect18Boundary n k s := by
  intro hphase
  have hsphase : 1 ≤ (n:ℝ)*(π/numeratorRadius s)^2 := by
    simpa only [original_principal_radius] using hphase
  have hhi := intermediate_height_le hN hs hsphase
  have budget := Aspect18AllHeights.budget checkedFrequencies hk hK hn ha hs
    (by simpa using hs) (by norm_num; exact hhi) hsphase
  obtain ⟨R,δ,hlt,hcap,hδ,hδhalf,hgap,hbudget⟩ := budget
  norm_num only [Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] at hbudget
  have hρ := numeratorRadius_pos s
  have hreg (l : ℤ) : ‖fourierRowPole s l‖ ≠ R := by
    intro h
    have he := hgap (fourierRowPole s l) h l
    rw [←original_row_pole_eq_point s l,sub_self,norm_zero] at he
    exact (not_le_of_gt hδ) he
  let r := numeratorRadius s
  let cost := radialAmplitudeCost k (fun j => ‖numeratorLogSeries s j‖)
  have hradial : (r/((π/r)*δ))*exp cost*(r/R)^n ≤ exp (-(17/8:ℝ)) := by
    have hscale : (2*r/((π/r)*δ))/2 = r/((π/r)*δ) := by ring
    rw [←hscale]
    exact hbudget.le
  have hlt' : ‖fourierRowPole s 0‖ < R := by rwa [original_principal_radius]
  have hcap' : R ≤ (1+3/(k:ℝ))*‖fourierRowPole s 0‖ := by rwa [original_principal_radius]
  refine ⟨R,hlt',hcap',hreg,?_⟩
  apply original_fourier_boundary_caps_of_scaled_trace (by omega) hs hlt'.le
    (B:=exp (-(17/8:ℝ))) (exp_pos _).le exp_aspect18_margin_lt
    (by linarith only [exp_aspect18_margin_lt])
  exact original_scaled_trace_of_budget (by omega) hs (hρ.trans hlt) hδ
    (hδhalf.trans (by norm_num)) hcap hgap le_rfl hradial

/-- Strict consecutive interlacing of the literal quotient rows throughout
the remaining intermediate slab between aspects eighteen and twenty. -/
theorem original_intermediate_aspect18_interlacing {n k : ℕ}
    (hn : 1000 ≤ n) (hN : n < 10000) (hk : 50 ≤ k) (hK : k ≤ 454)
    (hl : 18*k ≤ n) (hu : n ≤ 20*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) :=
  original_intermediate_aspect18_of_contour hn hN (by omega) hl hu
    (original_intermediate_aspect18_boundary hn hN hk hK hl)
    (fun s hs R => original_intermediate_aspect18_minor_caps hn hN hk hK hl hs (R:=R))

#print axioms original_intermediate_aspect18_boundary
#print axioms original_intermediate_aspect18_interlacing
end RepositoryQuotientAudit
