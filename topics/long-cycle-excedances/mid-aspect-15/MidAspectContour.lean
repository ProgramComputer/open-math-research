import IntermediateAspect18Contour
import LowerAspect13Phase
import LowerAspect13Trace
import LowerAspect13MinorSums

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances OpenMathResearch.LongCycleExcedances.RationalAmplitude
open OpenMathResearch.IntermediateMinorPoles LongCycles LongCycleFinite Real

open private poisson_peak_stirling from IntermediateMinorDensity
open private principal_coherentPole_sq from RepositoryPoleTransport
open private support_bound height_size from IntermediateMinorGeometry

/-- The original intermediate-size sample has the same phase margin as
in the lower-size contour once the principal tilt is bounded by its gamma mesh. -/
theorem original_mid_aspect_join_phase {n k : ℕ}
    (hn : 1000 ≤ n) (hk : 13 ≤ k) (ha : 13*k ≤ n) :
    principalPhaseX n k (uniformJoinLog n) < ((uniformJoinRank n:ℝ)+1)*π := by
  let s := uniformJoinLog n
  have hs := (medium_uniform_join_geometry_strong hn).2.2.2.1
  have hs₀ : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hp := lower_aspect13_radius_power ha hs (norm_nonneg (coherentPole s 0))
    (principal_coherentPole_sq s)
  have hD := gamma_mesh_peak (show 1 ≤ k-1 by omega) hs₀
  simp only [Nat.cast_add_one] at hD
  have hm := hD.trans (add_le_add (le_refl _) (poisson_peak_stirling (show 0 < k-1 by omega)))
  have hmesh : (∑' i : ℕ, poissonTerm (k-1) (s*(i+1:ℕ))) ≤ 1/s+2/(5*√((k-1:ℕ):ℝ)) := by
    simpa only [Nat.cast_add_one] using hm
  have him := (principal_tilt_im_le_gamma_mesh hs₀ hp).trans_lt
    (lower_aspect13_phase_mesh (by omega : 251 ≤ n) hk hs hmesh)
  have hangle : poleAngle s = uniformJoinAngle n := by
    rw [poleAngle,show s = uniformJoinLog n from rfl,medium_arctan_uniform_join hn]
    ring
  change principalPhaseX n k s < _
  rw [principalPhaseX,hangle]
  exact medium_uniform_join_phase_from_imag hn him

/-- Any minor pole of a middle-aspect circle has positive label 3, 5, 7,
or 9 after reflection. -/
theorem original_mid_aspect_minor_label {n k i : ℕ} {s r W : ℝ}
    (hk : 18 ≤ k) (hu : n ≤ 18*k) (hr : 0 < r) (hW : 0 < W)
    (hrsq : r^2=s^2+π^2) (hWsq : W^2=s^2+(((3+2*i:ℕ):ℝ)*π)^2)
    (hcap : W ≤ (1+3/(k:ℝ))*r) (hmid : 1 ≤ (n:ℝ)*(π/r)^2) : i < 4 := by
  let p := 3+2*i
  have hsize := height_size hr hrsq hmid
  have hnorm : 1+(s/π)^2 ≤ (n:ℝ) := by
    rw [div_pow,show 1+s^2/π^2 = (s^2+π^2)/π^2 by field_simp [pi_ne_zero]; ring]
    exact (div_le_iff₀ (sq_pos_of_pos pi_pos)).mpr (by linarith only [hsize])
  have hsup := support_bound (p:=p) (show 0 < k by omega) hW hrsq hWsq hcap
  have hK : (18:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < k := by positivity
  have hf : 6/(k:ℝ)+9/(k:ℝ)^2 ≤ (13/2)/(k:ℝ) := by
    field_simp [hk₀.ne']
    linarith only [hK]
  have hU : (n:ℝ) ≤ 18*(k:ℝ) := by exact_mod_cast hu
  have hbound : (p:ℝ)^2-1 ≤ 117 := calc
    _ ≤ (6/(k:ℝ)+9/(k:ℝ)^2)*(1+(s/π)^2) := hsup
    _ ≤ ((13/2)/(k:ℝ))*(18*(k:ℝ)) :=
      mul_le_mul hf (hnorm.trans hU) (by positivity) (by positivity)
    _ = _ := by field_simp; norm_num
  by_contra! h
  have hp : (11:ℝ) ≤ p := by exact_mod_cast (show 11 ≤ p by dsimp only [p]; omega)
  nlinarith only [hbound,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11) hp 2]

/-- A uniform height cut follows from the middle phase and a rational
upper enclosure for the exact principal radius. -/
theorem original_contour_height_le {n : ℕ} {s hi N : ℝ}
    (hphase : 1 ≤ (n:ℝ)*(π/numeratorRadius s)^2) (hN : (n:ℝ) ≤ N) (hN₁ : 1 ≤ N)
    (hhi : 0 ≤ hi) (hcap : (N-1)*(22/7)^2 ≤ hi^2) : s ≤ hi := by
  have hrsq : (numeratorRadius s)^2 = s^2+π^2 := sq_sqrt (by positivity)
  rw [div_pow,←mul_div_assoc,one_le_div (sq_pos_of_pos (numeratorRadius_pos s)),hrsq] at hphase
  have hπ : π ≤ (22/7:ℝ) := by linarith only [pi_lt_d6]
  have h := mul_le_mul_of_nonneg_right hN (sq_nonneg π)
  have hπsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pi_pos.le hπ 2)
    (sub_nonneg.mpr hN₁)
  exact le_of_sq_le_sq (by linarith only [hphase,h,hπsq,hcap]) hhi

/-- Join the original intermediate exterior list to the common contour,
with both real-log and minor residue certificates on the same radius. -/
theorem original_mid_aspect_of_budgets {n k sizeFloor aspect : ℕ} {loss : ℚ}
    (hn : 1000 ≤ n) (hN : n < 10000) (hk : 18 ≤ k) (ha : 13*k ≤ n) (hu : n ≤ 18*k)
    (hsize : sizeFloor ≤ n) (haspect : aspect*k ≤ n) (hLoss : radialHarmonicCost k ≤ loss)
    (budget : ∀ s : ℝ, 0 ≤ s → 1 ≤ (n:ℝ)*(π/numeratorRadius s)^2 →
      TwoCircleBudgetAt n k 2 s (numeratorRadius s) (contourLogCost (loss:ℝ) k s) (13/8))
    (minor : ∀ s : ℝ, 5 ≤ s → 1 ≤ (n:ℝ)*(π/numeratorRadius s)^2 →
      ∃ b : Box, b.Admissible ∧ b.Contains k s ∧ Box.checksAt sizeFloor aspect 4 b = true) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  apply original_wide_interlacing_of_signs_and_exterior hn (by omega) (by omega) _
    (original_mid_aspect_join_phase hn (by omega) ha)
    (original_intermediate_exterior_before_fractional_sample hn hN (by omega) (by omega) (by omega))
  intro s hs _p _r _S _T _U _a _Y hphase
  have hphase' : 1 ≤ (n:ℝ)*(π/‖fourierRowPole s 0‖)^2 := hphase
  have hp := hphase'
  rw [original_principal_radius] at hp
  obtain ⟨R,hlo,hhi,hreg,hB⟩ := contour_boundary_of_budget (by omega) hLoss hs (budget s hs hp)
  obtain ⟨M₀,M₁,hM,hB₀,hB₁,hhalf,hjoint⟩ := original_minor_caps_of_certificates
    hsize hN (by omega) haspect (original_mid_aspect_minor_label hk hu)
    (fun h => minor s h hp) hs hhi hphase'
  have hρ : 0 < ‖fourierRowPole s 0‖ := by
    rw [original_principal_radius]
    exact numeratorRadius_pos s
  exact original_signs_at_fourier_contour (by omega) hs (hρ.trans hlo) hlo hreg
    hB hM hB₀ hB₁ hhalf hjoint

#print axioms original_mid_aspect_join_phase
#print axioms original_mid_aspect_minor_label
#print axioms original_contour_height_le
#print axioms original_mid_aspect_of_budgets
end RepositoryQuotientAudit
