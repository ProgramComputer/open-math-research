import SmallAspectCutoffCosts
import RepositoryFourErrorDeterminant
import IntermediatePrincipal

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

noncomputable section
namespace RepositoryQuotientAudit
open Filter Real Finset OpenMathResearch.LongCycleExcedances CycleProbability
open scoped Topology

private def sharpMultipleCost (lower upper : ℕ) (q : ℕ → ℕ) : ℚ :=
  ∑ b ∈ range 241, if 4*(lower-1) < b ∧ b+5 ≤ 5*upper then
    linearSlabLower 0 * upper / (6/5) *
      (((q b : ℚ) - (2^24*coarseSubtract 0 b : ℕ)) / linearScale) *
      ((coarseZerothTable (coarseShapeIndex (coarseBinY lower upper b)) : ℚ) /
        linearScale)
    else 0

private def sharpSmallAspectCost (lower upper : ℕ) (ratio : ℚ) : ℚ :=
  let q := coarseOriginalLedger 0
  coarsePrincipalCost lower q + coarseNonprincipalHead lower upper q +
    coarseRegularHead 0 lower q + (smallAspectSingle lower + ratio * sharpMultipleCost lower upper q)

private theorem sharp_small_aspect_cost_margins :
    sharpSmallAspectCost 2 3 (706749/10^6) + 52291/10^6 ≤ 54/55 ∧
    sharpSmallAspectCost 3 4 (816084/10^6) + 33671/10^6 ≤ 54/55 := by
  constructor <;> decide +kernel

private theorem sharp_multiple_head_le (lower upper : ℕ) (hu : 0 < upper) (hx : upper ≤ 48) (q : ℕ → ℕ)
    (hq : q 0 = linearScale) (hrec : ∀ m < 240, ∑ ij ∈ antidiagonal m,
      (ij.1+1)*linearSlabTable 0 (ij.1+1)*q ij.2 ≤ (m+1)*q (m+1)*linearScale) :
    atomMultipleHeadEstimateWithKernel 0 lower upper upper q ≤ (sharpMultipleCost lower upper q : ℝ) := by
  unfold atomMultipleHeadEstimateWithKernel sharpMultipleCost
  dsimp only
  rw [Rat.cast_sum]
  apply sum_le_sum
  intro b hb
  by_cases h : 4*(lower-1)<b ∧ b+5≤5*upper
  · simp only [if_pos h]
    push_cast
    have hbg := rounded_gap_nonnegative (by decide : 0<linearScale) _ q hq hrec
      (show 0<b by omega) (show b≤240 by have := mem_range.mp hb; omega)
    have hgap : (0:ℝ) ≤ q b-(linearSlabTable 0 b:ℝ) := sub_nonneg.mpr (by exact_mod_cast hbg)
    have hsub : (q b:ℝ)-(linearSlabTable 0 b:ℝ) ≤
        (q b:ℝ)-(2^24:ℝ)*coarseSubtract 0 b := by
      apply sub_le_sub_left
      exact_mod_cast coarse_subtract_le 0 b
    rw [show (2:ℝ)^24=16777216 by norm_num] at hsub
    have hm := (coarse_bin_moments lower upper b hu hx).1
    have hw : (0:ℝ) ≤ linearSlabLower 0 * (upper:ℝ) / (6/5) :=
      div_nonneg (mul_nonneg (by norm_num [linearSlabLower,linearSlabQuarter]) (Nat.cast_nonneg _)) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hm (mul_nonneg hw (div_nonneg hgap (by positivity)))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hsub (by positivity)) hw) (by positivity))
  · simp [h]

private theorem sharp_scale {k n upper : ℕ} (hu : upper = 3 ∨ upper = 4)
    (hk : 1667 ≤ k) (hhi : n ≤ upper*k) {θ : ℝ} (hS : 0 < sin θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) :
    (linearSlabLower 0:ℝ)/((k:ℝ)*sin θ) ≤
      if upper = 3 then 706749/10^6 else 816084/10^6 := by
  have hkr : (1667:ℝ) ≤ k := by exact_mod_cast hk
  have hnr : (n:ℝ) ≤ (upper:ℝ)*k := by exact_mod_cast hhi
  have hks : 0 < (k:ℝ)*sin θ := by positivity
  have h := hU.trans (mul_le_mul_of_nonneg_right hnr (sq_nonneg _))
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ (k:ℝ) by positivity)
  rw [div_le_iff₀ hks]
  rcases hu with rfl | rfl
  · norm_num [linearSlabLower,linearSlabQuarter] at hh ⊢
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    nlinarith only [hh,hkr]
  · norm_num [linearSlabLower,linearSlabQuarter] at hh ⊢
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    nlinarith only [hh,hkr]

private theorem sharp_slab_bound {lower upper j n : ℕ}
    (hl : lower = 2 ∨ lower = 3) (hu : upper = 3 ∨ upper = 4)
    (hk : 1667 ≤ j+2) (hlo : lower*(j+2) ≤ n) (hhi : n ≤ upper*(j+2))
    {θ : ℝ} (hS : 0 < sin θ) (hC : 0 ≤ cos θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2)
    {ratio margin : ℚ} (hr : ratio = if upper = 3 then 706749/10^6 else 816084/10^6)
    (hcost : sharpSmallAspectCost lower upper ratio + margin ≤ 54/55) :
    (margin:ℝ) < scaledOriginalDeterminant (j+2) n θ := by
  let q := coarseOriginalLedger 0
  have hq := coarseOriginalLedger_zero 0
  have hrq := coarseOriginalLedger_recurrence 0
  have hx : upper ≤ linearSlabX 0 := by change upper ≤ 6; omega
  have hhi' := hhi.trans (Nat.mul_le_mul_right (j+2) hx)
  have hsize : 10000 ≤ linearSlabX 0*(j+2) := by
    change 10000 ≤ 6*(j+2)
    omega
  have hl' : 0 < lower := by omega
  have hkn : j+2 ≤ n := (show j+2 ≤ lower*(j+2) by simpa using Nat.mul_le_mul_right (j+2) hl').trans hlo
  have hd := originalProbability_spec (show 2 ≤ j+2 by omega)
  have hcap : (linearSlabLower 0:ℝ)/((j+2:ℕ)*sin θ) ≤ (ratio:ℝ) := by
    have h := sharp_scale hu hk hhi hS hU
    rw [hr]
    split_ifs at h ⊢ <;> push_cast at h ⊢ <;> exact h
  have hr0 : (0:ℝ) ≤ (ratio:ℝ) := by rw [hr]; split_ifs <;> norm_num
  have lim : originalScaledPrincipal j θ - (sharpSmallAspectCost lower upper ratio:ℝ) ≤
      scaledOriginalDeterminant (j+2) n θ := by
    apply determinant_of_window_errors hS (original_angular_window_limit (by omega) hS hC)
    apply Eventually.of_forall
    intro M
    let A := symmetricPoleWindow M
    have h₁ := intermediate_principal_head 0 hsize hhi' hlo hS hU A q hq hrq
    have h₂ := (nonprincipal_slab_head_of_spec_of_slab_size_with_upper 0 hd hsize hx hhi hl' hlo hS hU A q hq hrq).trans
      (nonprincipal_head_le_coarse lower (by omega : 0 < upper) (by omega : upper ≤ 48) q)
    have h₃ := (regular_slab_head_of_spec_of_slab_size 0 hd hsize hhi' hl' hlo hS hU A q hq hrq).trans
      (regular_head_le_coarse 0 lower q)
    have hm := (multiple_atom_slab_head_on_range_of_virtual_size_with_kernel 0 hd hsize le_rfl hx hhi hl' hlo
      (t:=n+1-(j+2)) (by omega) hS hU hcap A q hq hrq).trans
      (mul_le_mul_of_nonneg_left (sharp_multiple_head_le lower upper (by omega) (by omega) q hq hrq) hr0)
    have h₄ := (cutoff_jump_split hd (by omega) hkn hS A).trans (add_le_add
      (small_aspect_single_of_spec_of_slab_size hl hd hsize hlo hhi' hS hU A) hm)
    have he := finite_determinant_against_row hd (by omega) hkn M hS
    have hp := principal_row_discrepancy M j n (originalProbability (j+2)) hS
    dsimp only [A] at h₁ h₂ h₃ h₄
    dsimp only at he ⊢
    unfold sharpSmallAspectCost
    push_cast
    rw [coarse_principal_cost_cast]
    dsimp only [q] at h₁ h₂ h₃ h₄
    simp only [Nat.cast_add, Nat.cast_ofNat] at he hp
    linarith only [he,hp,h₁,h₂,h₃,h₄]
  have base := intermediate_principal_lower 0 hsize hhi' hS hU
  change (54/55:ℝ) < originalScaledPrincipal j θ at base
  have budget := (Rat.cast_le (K:=ℝ)).mpr hcost
  push_cast at budget
  linarith only [base,budget,lim]

/-- Positive determinant for the actual two rows in both low aspect bands at cutoff at least 1667. -/
theorem original_small_aspect_determinant_at_1667 {n k : ℕ} (hk : 1667 ≤ k)
    (hlo : 2*k ≤ n) (hhi : n ≤ 4*k) {θ : ℝ} (hS : 0 < sin θ) (hC : 0 ≤ cos θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) : 33671/10^6 < scaledOriginalDeterminant k n θ := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
  by_cases h : n ≤ 3*(j+2)
  · have bound := sharp_slab_bound (Or.inl rfl) (Or.inl rfl) hk hlo h hS hC hU
        rfl sharp_small_aspect_cost_margins.1
    norm_num at bound ⊢
    linarith only [bound]
  · have bound := sharp_slab_bound (Or.inr rfl) (Or.inr rfl) hk
      (show 3*(j+2) ≤ n by omega) hhi hS hC hU rfl sharp_small_aspect_cost_margins.2
    norm_num at bound ⊢
    exact bound

#check @original_small_aspect_determinant_at_1667
#print axioms original_small_aspect_determinant_at_1667
end RepositoryQuotientAudit
