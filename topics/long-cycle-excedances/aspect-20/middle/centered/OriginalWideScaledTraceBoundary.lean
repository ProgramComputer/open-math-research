import RepositoryFourierPairedRows
import SmallCutoffAmplitude

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances Real

open private pi_le_row_pole_norm from RepositoryContourCoefficient

/-- A pointwise estimate for the scaled original trace yields both adjacent
Fourier boundary terms on the same selected circle. -/
theorem original_fourier_boundary_caps_of_scaled_trace {n k : ℕ} (hk : 2 ≤ k) {s R B B₀ B₁ : ℝ}
    (hs : 0 ≤ s) (hR : ‖fourierRowPole s 0‖ ≤ R)
    (hB : 0 ≤ B) (hB₀ : B < B₀) (hB₁ : 2*B < B₁)
    (htrace :
      let p := fourierRowPole s 0
      let r := ‖p‖
      let T := contourNumerator k s
      let W := r/(2*‖T p‖)*(r/R)^n
      ∀ y : ℝ, W*‖originalFourierTrace k s R y‖ ≤ (π/r)*B) :
    OriginalFourierBoundaryCaps n k s R B₀ B₁ := by
  let p := fourierRowPole s 0
  let r := ‖p‖
  let T := contourNumerator k s
  let U := ‖T p‖
  let S := π/r
  let C := s/r
  let f := originalFourierTrace k s R
  let F := normalizedFourierIntegral f
  let W := r/(2*U)*(r/R)^n
  have hπr : π ≤ r := pi_le_row_pole_norm s 0
  have hr : 0 < r := pi_pos.trans_le hπr
  have hR₀ : 0 < R := hr.trans_le hR
  have hU : 0 < U := by
    dsimp only [U,T,contourNumerator]
    rw [seriesValue_original_coherentTilt hk,Complex.norm_exp]
    exact exp_pos _
  have hW : 0 < W := by dsimp only [W]; positivity
  have hS : 0 < S := div_pos pi_pos hr
  have hS₁ : S ≤ 1 := (div_le_one hr).mpr hπr
  have hc : |C| ≤ 1 := by
    have hp : p.re = s := by simp [p,fourierRowPole]
    have hn := Complex.abs_re_le_norm p
    rw [hp,abs_of_nonneg hs] at hn
    dsimp only [C]
    rw [abs_of_nonneg (div_nonneg hs hr.le)]
    exact (div_le_one hr).mpr hn
  have hratio : ‖(r:ℂ)/(R:ℂ)‖ ≤ 1 := by
    rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hr,abs_of_pos hR₀]
    exact (div_le_one hR₀).mpr hR
  have hsup (y : ℝ) : ‖f y‖ ≤ (S*B)/W := by
    apply (le_div_iff₀ hW).mpr
    calc
      ‖f y‖ * W = W * ‖f y‖ := mul_comm _ _
      _ ≤ S*B := htrace y
  have hF (j : ℤ) : W*‖F j‖ ≤ S*B := by
    have h := (le_div_iff₀ hW).mp (normalized_coefficient_le_sup hsup j)
    simpa only [mul_comm] using h
  have hadj : ‖((r:ℂ)/(R:ℂ))*F ((n:ℤ)+1)-(C:ℂ)*F n‖ ≤ ‖F ((n:ℤ)+1)‖+‖F n‖ := by
    apply (norm_sub_le _ _).trans
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hnext := mul_le_mul_of_nonneg_right hratio (norm_nonneg (F ((n:ℤ)+1)))
    have hold := mul_le_mul_of_nonneg_right hc (norm_nonneg (F n))
    simp only [one_mul] at hnext hold
    exact add_le_add hnext hold
  change W*‖F n‖ < B₀ ∧
    W*‖((r:ℂ)/(R:ℂ))*F ((n:ℤ)+1)-(C:ℂ)*F n‖ < B₁*S
  constructor
  · exact (hF n).trans_lt ((mul_le_mul_of_nonneg_right hS₁ hB).trans_lt (by simpa using hB₀))
  · have h := mul_le_mul_of_nonneg_left hadj hW.le
    rw [mul_add] at h
    linarith only [h,hF n,hF ((n:ℤ)+1), mul_lt_mul_of_pos_right hB₁ hS]

theorem original_fourier_boundary_pair_of_scaled_trace {n k : ℕ} (hk : 2 ≤ k) {s R : ℝ}
    (hs : 0 ≤ s) (hR : ‖fourierRowPole s 0‖ ≤ R)
    (htrace :
      let p := fourierRowPole s 0
      let r := ‖p‖
      let T := contourNumerator k s
      let W := r/(2*‖T p‖)*(r/R)^n
      ∀ y : ℝ, W*‖originalFourierTrace k s R y‖ ≤ (π/r)/100) :
    OriginalFourierBoundaryPair n k s R := by
  have hb : OriginalFourierBoundaryCaps n k s R (1/25) (1/25) := by
    apply original_fourier_boundary_caps_of_scaled_trace hk hs hR
      (B:=1/100) (by norm_num) (by norm_num) (by norm_num)
    intro _p _r _T _W y
    exact (htrace y).trans_eq (by ring)
  exact ⟨hb.1,hb.2.trans_eq (by ring)⟩

#print axioms original_fourier_boundary_caps_of_scaled_trace
#print axioms original_fourier_boundary_pair_of_scaled_trace
end RepositoryQuotientAudit
