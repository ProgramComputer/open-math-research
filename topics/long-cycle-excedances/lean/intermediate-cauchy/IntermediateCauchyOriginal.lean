import IntermediateCauchyPair
import RepositorySmallBoundary

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real RepositoryQuotientAudit

/-- Uniform original-row boundary errors at the finite cutoffs, including
the signed old/next combination on the same separated circle. -/
theorem original_intermediate_normalized_fourier_errors {k n : ℕ} (hn : 1000 ≤ n) (hu : n < 10000) (haspect : 100*k ≤ n)
    (hk : 8 ≤ k) (hku : k ≤ 99) {s : ℝ} (hs : 0 ≤ s) :
    let x := (n:ℝ)/k
    let p := (s:ℂ)+(π:ℂ)*Complex.I
    let r := ‖p‖
    let c := min (1/25:ℝ) (4/x)
    let T := seriesValue (coherentTilt k (-Real.exp (-s)))
    let S := π/r
    1 ≤ (n:ℝ)*S^2 →
    ∃ a ∈ ({2-2*c,2}:Set ℝ), ∃ R : ℝ, 0<R ∧ R^2=r^2*(1+a/(k:ℝ)) ∧
      (∀ l : ℤ, c*r^2/(k:ℝ) ≤ |R^2-‖fourierRowPole s l‖^2|) ∧
      let F := normalizedFourierIntegral (originalFourierTrace k s R)
      let W := r/(2*‖T p‖)*(r/R)^n
      W*‖F n‖ < 1/25 ∧ W*‖((r:ℂ)/(R:ℂ))*F ((n:ℤ)+1)-(s/r:ℝ)*F n‖ < S/25 := by
  intro x p r c T S hm
  have hnr : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have hnu : (n:ℝ) ≤ 10000 := by exact_mod_cast (show n≤10000 by omega)
  have hx100 : (100:ℝ)*k ≤ n := by exact_mod_cast haspect
  have hkr : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hkur : (k:ℝ) ≤ 100 := by exact_mod_cast (by omega : k ≤ 100)
  have hk0 : (0:ℝ)<k := by linarith
  have hr2 : r^2=s^2+π^2 := by
    dsimp [r,p]; rw [Complex.sq_norm,Complex.normSq_apply]; simp; ring
  have hr : 0<r := by nlinarith [norm_nonneg p,sq_pos_of_pos pi_pos]
  have hS : 0 ≤ S := div_nonneg pi_pos.le hr.le
  have hC : |s/r| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hs hr.le),div_le_one hr]
    apply le_of_sq_le_sq _ hr.le
    linarith only [hr2,sq_nonneg π]
  let G := numeratorLog k (fun j => (cutoffLogCoefficient k (-Real.exp (-s)) j : ℂ))
  have hT (w : ℂ) : T w = Complex.exp (G w) := seriesValue_original_coherentTilt (by omega) _ _
  have hU : 0<‖T p‖ := by rw [hT,Complex.norm_exp]; exact exp_pos _
  obtain ⟨a,ha,hal,hah,R,hR,hR2,hrR,hhi,hgap,hreg⟩ :=
    small_cutoff_selected_circle_of_aspect hx100 hkr hr hr2 hm
  refine ⟨a,ha,R,hR,hR2,hgap,?_⟩
  let M : ℝ := if 50 ≤ k then 32 else if 10 ≤ k then 60 else 65
  have scaled := intermediate_cauchy_decay hn hk haspect hr hR hal hR2
    (le_refl M)
  apply intermediate_cauchy_pair hnu hr hrR hU hC hS hm scaled (originalFourierTrace k s R)
  intro y
  let w := circleMap 0 R y
  have hw : ‖w‖=R := (norm_circleMap_zero R y).trans (abs_of_pos hR)
  have hlo : r ≤ ‖w‖ := hw ▸ hrR
  have hhi' : ‖w‖ ≤ (1+1/(k:ℝ))*r := hw ▸ hhi
  simp only [originalFourierTrace]
  change r*‖T w/(1+Complex.exp (w-s))‖/‖T p‖ ≤ _
  rw [hT,hT]
  have virtual : 1 ≤ (10000:ℝ)*(π/r)^2 :=
    hm.trans (mul_le_mul_of_nonneg_right hnu (sq_nonneg _))
  have md : r/10000 ≤ r/(n:ℝ) := div_le_div_of_nonneg_left hr.le (by linarith only [hnr]) hnu
  apply small_cutoff_amplitude (by norm_num : (10000:ℝ) ≤ 10000) hkr hkur hs G w hw virtual hrR hhi
    (fun l => md.trans (hreg w hw l))
  rw [←hw]
  by_cases hk50 : 50 ≤ k
  · simpa only [M,if_pos hk50] using
      (original_small_cutoff_fifty_contraction hk50 (by omega) hs w hlo hhi').le
  · by_cases hk10 : 10 ≤ k
    · simpa only [M,if_neg hk50,if_pos hk10] using
        (original_small_cutoff_ten_contraction hk10 (by omega) hs w hlo hhi').le
    · simpa only [M,if_neg hk50,if_neg hk10] using
        (original_eight_nine_contraction hk (by omega) hs w hlo hhi').le

#print axioms original_intermediate_normalized_fourier_errors
end OpenMathResearch.LongCycleExcedances
