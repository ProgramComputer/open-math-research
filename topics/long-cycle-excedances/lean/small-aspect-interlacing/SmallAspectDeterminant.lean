import SmallAspectCutoffCosts
import RepositoryFourErrorDeterminant

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Filter Real Finset OpenMathResearch.LongCycleExcedances CycleProbability
open scoped Topology

private theorem low_aspect_slab_bound {lower upper j n : ℕ}
    (hl : lower = 2 ∨ lower = 3) (hu : upper = 3 ∨ upper = 4)
    (hsize : 10000 ≤ upper*(j+2)) (hlo : lower*(j+2) ≤ n) (hhi : n ≤ upper*(j+2))
    {θ : ℝ} (hS : 0 < sin θ) (hC : 0 ≤ cos θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2)
    {ratio margin : ℚ} (hr : ratio = if upper = 3 then 1/2 else 73/109)
    (hcost : smallAspectCost lower upper ratio + margin ≤ 54/55) :
    (margin:ℝ) < scaledOriginalDeterminant (j+2) n θ := by
  let q := coarseOriginalLedger 0
  have hq := coarseOriginalLedger_zero 0
  have hrq := coarseOriginalLedger_recurrence 0
  have hx : upper ≤ linearSlabX 0 := by change upper ≤ 6; omega
  have hupper := Nat.mul_le_mul_right (j+2) hx
  have hhi' := hhi.trans hupper
  have hsize' := hsize.trans hupper
  have hUV := slab_angle_at_upper_row hhi hU
  have hl' : 0 < lower := by omega
  have hkn : j+2 ≤ n := (show j+2 ≤ lower*(j+2) by simpa using Nat.mul_le_mul_right (j+2) hl').trans hlo
  have hd := originalProbability_spec (show 2 ≤ j+2 by omega)
  have hcap : (linearSlabLower 0:ℝ)/((j+2:ℕ)*sin θ) ≤ (ratio:ℝ) := by
    have h := slab_zero_atom_scale hu hsize le_rfl hS hUV
    rw [hr]
    split_ifs at h ⊢ <;> push_cast at h ⊢ <;> exact h
  have hr0 : (0:ℝ) ≤ (ratio:ℝ) := by rw [hr]; split_ifs <;> norm_num
  have lim : originalScaledPrincipal j θ - (smallAspectCost lower upper ratio:ℝ) ≤
      scaledOriginalDeterminant (j+2) n θ := by
    apply determinant_of_window_errors hS (original_angular_window_limit (by omega) hS hC)
    apply Eventually.of_forall
    intro M
    let A := symmetricPoleWindow M
    have h₁ := slab_principal_head_tail_of_spec 0 hd hsize hupper hlo hS hUV A q hq hrq
    have h₂ := (nonprincipal_slab_head_of_spec_of_slab_size 0 hd hsize' hhi' hl' hlo hS hU A q hq hrq).trans
      (nonprincipal_head_le_coarse lower (by decide : 0 < linearSlabX 0) (by decide) q)
    have h₃ := (regular_slab_head_of_spec_of_slab_size 0 hd hsize' hhi' hl' hlo hS hU A q hq hrq).trans
      (regular_head_le_coarse 0 lower q)
    have hm := (multiple_atom_slab_head_on_range_of_virtual_size 0 hd hsize' hx hhi hl' hlo
      (t:=n+1-(j+2)) (by omega) hS hU hcap A q hq hrq).trans
      (mul_le_mul_of_nonneg_left (small_aspect_multiple_head_le lower upper q hq hrq) hr0)
    have h₄ := (cutoff_jump_split hd (by omega) hkn hS A).trans (add_le_add
      (small_aspect_single_of_spec_of_slab_size hl hd hsize' hlo hhi' hS hU A) hm)
    have he := finite_determinant_against_row hd (by omega) hkn M hS
    have hp := principal_row_discrepancy M j n (originalProbability (j+2)) hS
    dsimp only [A] at h₁ h₂ h₃ h₄
    dsimp only at he ⊢
    unfold smallAspectCost
    push_cast
    rw [coarse_principal_cost_cast]
    dsimp only [q] at h₁ h₂ h₃ h₄
    simp only [Nat.cast_add, Nat.cast_ofNat] at he hp
    linarith only [he,hp,h₁,h₂,h₃,h₄]
  have base := original_scaled_principal_low hsize (Nat.mul_le_mul_right (j+2)
    (show upper ≤ 10 by omega)) hS hUV
  have budget := (Rat.cast_le (K:=ℝ)).mpr hcost
  push_cast at budget
  linarith only [base,budget,lim]

/-- The two low aspect ranges share the smaller of the two certified determinant margins. -/
theorem original_small_aspect_determinant {n k : ℕ} (hn : 10000 ≤ n) (hk : 2 ≤ k)
    (hlo : 2*k ≤ n) (hhi : n ≤ 4*k) {θ : ℝ} (hS : 0 < sin θ) (hC : 0 ≤ cos θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) : 19697/10^6 < scaledOriginalDeterminant k n θ := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
  by_cases h : n ≤ 3*(j+2)
  · have bound := low_aspect_slab_bound (Or.inl rfl) (Or.inl rfl) (hn.trans h) hlo h hS hC hU
        rfl small_aspect_cost_margins.1
    norm_num at bound ⊢
    exact bound
  · have bound := low_aspect_slab_bound (Or.inr rfl) (Or.inr rfl) (hn.trans hhi)
      (show 3*(j+2) ≤ n by omega) hhi hS hC hU rfl small_aspect_cost_margins.2
    norm_num at bound ⊢
    linarith only [bound]

/-- The same determinant margin holds below size 10000 in the aspect 2–3 slab
once its upper size reaches 10000. All determinant rows remain at n. -/
theorem original_small_aspect_upper_three_determinant {n k : ℕ} (hsize : 10000 ≤ 3*k) (hk : 2 ≤ k)
    (hlo : 2*k ≤ n) (hhi : n ≤ 3*k) {θ : ℝ} (hS : 0 < sin θ) (hC : 0 ≤ cos θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) : 19697/10^6 < scaledOriginalDeterminant k n θ := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
  have bound := low_aspect_slab_bound (Or.inl rfl) (Or.inl rfl) hsize hlo hhi hS hC hU
    rfl small_aspect_cost_margins.1
  norm_num at bound ⊢
  exact bound

#print axioms original_small_aspect_determinant
#print axioms original_small_aspect_upper_three_determinant
end RepositoryQuotientAudit
