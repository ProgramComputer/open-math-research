import SmallAspectCutoffCosts
import UpperFourPoleCosts
import Batteries.Tactic.OpenPrivate
import RepositoryFourErrorDeterminant
import IntermediatePrincipal

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

noncomputable section
namespace RepositoryQuotientAudit
open Filter Real Finset OpenMathResearch.LongCycleExcedances CycleProbability
open scoped Topology

open private cutoff_mass_rounding cutoff_star_rounding from CutoffSingleSlabs
open private cast_regularBinWeightRat from CoarseBinHeads
open private upper_four_star_bound from UpperFourEnvelope

private def singleInnerShape (lower : ℕ) : ℚ := (((lower-1:ℕ):ℚ)-1/1000)/640

private def upperFourSingleCost (lower : ℕ) : ℚ :=
  regularBinWeightRat lower 4 * ((cutoffMassNat (1/640):ℚ)/linearScale) *
    (210/256) / upperFourRadius^2

private def upperFourMultipleCost (lower upper : ℕ) (subtraction : ℕ → ℕ) : ℚ :=
  ∑ b ∈ range 241, if 4*(lower-1) < b ∧ b+5 ≤ 5*upper then
    upperFourRadius * upper / (6/5) *
      (((coarseOriginalLedger 0 b : ℚ) - (coarseLift*subtraction b : ℕ)) / linearScale) *
      ((coarseZerothTable (coarseShapeIndex (coarseBinY lower upper b)) : ℚ) /
        linearScale)
    else 0

private def upperFourCost (lower upper : ℕ) (ratio : ℚ) (subtraction : ℕ → ℕ) : ℚ :=
  let q := coarseOriginalLedger 0
  coarsePrincipalCost lower q + coarseNonprincipalHead lower upper q +
    upperFourRegularCost lower upper + (upperFourSingleCost lower + ratio * upperFourMultipleCost lower upper subtraction)

private theorem upper_four_cost_margins :
    upperFourCost 2 3 (862501/10^6) upperFourSubtract + 111544/10^6 ≤ 54/55 ∧
    upperFourCost 3 4 (995930/10^6) upperFourSubtract + 64071/10^6 ≤ 54/55 := by
  constructor <;> decide +kernel

/-- The original subtraction alone leaves both upper bounds above the principal margin. -/
theorem upper_four_old_subtraction_insufficient :
    (54/55:ℚ) < upperFourCost 2 3 (862501/10^6) (coarseSubtract 0) ∧
    (54/55:ℚ) < upperFourCost 3 4 (995930/10^6) (coarseSubtract 0) := by
  constructor <;> decide +kernel

private theorem upper_four_single_head {n k lower : ℕ} {d : ℕ → ℝ}
    (hd : Spec k d) (hk : 1000 ≤ k) (hl : lower = 2 ∨ lower = 3)
    (hlo : lower*k ≤ n) (hhi : n ≤ 4*k) {θ : ℝ} (hS : 0 < sin θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) (A : Finset ℤ) :
    singleCutoffPrimitiveCost k n d θ A ≤ (upperFourSingleCost lower : ℝ) := by
  have hI : (singleInnerShape lower:ℝ) =
      ((((lower-1:ℕ):ℝ)-1/(1000:ℝ))*(6/5)/(192*(4:ℝ))) := by
    dsimp only [singleInnerShape]
    push_cast
    ring
  have ho : (0:ℝ) < 1/640 := by norm_num
  have hog : (1:ℝ) ≤ 3*(1/640)*(2*((31:ℕ):ℝ)+1)^2 := by norm_num
  have hi : 0 < (singleInnerShape lower:ℝ) ∧ 1 ≤ 3*(singleInnerShape lower:ℝ)*63^2 := by
    rcases hl with rfl | rfl <;> norm_num [singleInnerShape]
  have hc : linearShape 1000 4 4 ≤ singleInnerShape lower := by
    rcases hl with rfl | rfl <;> norm_num [linearShape,rationalDegreeFloor,singleInnerShape]
  have hp : 0 < linearShape 1000 4 4 := by norm_num [linearShape,rationalDegreeFloor]
  have hstar := (Nat.add_le_add (linear_head_antitone hp.le hc)
    (linear_half_tail_antitone hp hc)).trans upper_four_star_bound
  have hStarReal : (cutoffStarNat (singleInnerShape lower):ℝ)/linearScale ≤ (210/256:ℝ) := by
    apply (div_le_iff₀ (by norm_num [linearScale])).mpr
    calc
      _ ≤ (((210*(linearScale/256)):ℕ):ℝ) := by exact_mod_cast hstar
      _ = (210/256:ℝ)*(linearScale:ℝ) := by norm_num [linearScale]
  have hq : ((1/640:ℚ):ℝ) = (1/640:ℝ) := by norm_num
  have hm : (∑ a ∈ A, oddBinKernel (1/640) a) ≤ (cutoffMassNat (1/640):ℝ)/linearScale := by
    apply (all_pole_zeroth_moment ho 31 hog A).trans
    simpa only [hq] using cutoff_mass_rounding (1/640)
  have hv (a : ℤ) := (cutoff_star_rounding A a hi.1 hi.2).trans hStarReal
  have hO : (1/640:ℝ) = (6/5)/(192*(4:ℝ)) := by norm_num
  rw [hO] at hm
  simp_rw [hI] at hv
  have h := single_cutoff_primitive_lattice_from_two hd (by decide : 193 ≤ 1000) hk
    (by omega : 2 ≤ lower) hlo (by norm_num : 0 < (4:ℝ)) (by exact_mod_cast hhi)
    (by norm_num : (0:ℝ) ≤ 6/5) hS hU (by norm_num [upperFourRadius] : 0 < (upperFourRadius:ℝ))
    (upper_four_radius_le hk hhi hS hU)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 210/256) A hm hv
  unfold upperFourSingleCost
  push_cast
  rw [cast_regularBinWeightRat]
  exact h

private theorem upper_four_multiple_head_cost (lower upper : ℕ) (hu : 0 < upper) (hx : upper ≤ 48) :
    upperFourMultipleHead lower upper ≤ (upperFourMultipleCost lower upper upperFourSubtract : ℝ) := by
  unfold upperFourMultipleHead upperFourMultipleCost
  dsimp only
  rw [Rat.cast_sum]
  apply sum_le_sum
  intro b hb
  by_cases h : 4*(lower-1)<b ∧ b+5≤5*upper
  · simp only [if_pos h]
    push_cast
    have hbg := rounded_gap_nonnegative (by decide : 0<linearScale)
      upperFourLinear (coarseOriginalLedger 0) (coarseOriginalLedger_zero 0) upper_four_recurrence
      (show 0<b by omega) (show b≤240 by have := mem_range.mp hb; omega)
    have hgap : (0:ℝ) ≤ coarseOriginalLedger 0 b-(upperFourLinear b:ℝ) := sub_nonneg.mpr (by exact_mod_cast hbg)
    have hsub : (coarseOriginalLedger 0 b:ℝ)-(upperFourLinear b:ℝ) ≤
        (coarseOriginalLedger 0 b:ℝ)-(coarseLift:ℝ)*upperFourSubtract b := by
      apply sub_le_sub_left
      exact_mod_cast upper_four_subtract_le b
    have hm := (coarse_bin_moments lower upper b hu hx).1
    have hw : (0:ℝ) ≤ upperFourRadius * (upper:ℝ) / (6/5) :=
      div_nonneg (mul_nonneg (by norm_num [upperFourRadius]) (Nat.cast_nonneg _)) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hm (mul_nonneg hw (div_nonneg hgap (by positivity)))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hsub (by positivity)) hw) (by positivity))
  · simp [h]

private theorem upper_four_scale {k n upper : ℕ} (hu : upper = 3 ∨ upper = 4)
    (hk : 1000 ≤ k) (hhi : n ≤ upper*k) {θ : ℝ} (hS : 0 < sin θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) :
    (upperFourRadius:ℝ)/((k:ℝ)*sin θ) ≤
      if upper = 3 then 862501/10^6 else 995930/10^6 := by
  have hkr : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have hnr : (n:ℝ) ≤ (upper:ℝ)*k := by exact_mod_cast hhi
  have hks : 0 < (k:ℝ)*sin θ := by positivity
  have h := hU.trans (mul_le_mul_of_nonneg_right hnr (sq_nonneg _))
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ (k:ℝ) by positivity)
  rw [div_le_iff₀ hks]
  rcases hu with rfl | rfl
  · norm_num [upperFourRadius] at hh ⊢
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    nlinarith only [hh,hkr]
  · norm_num [upperFourRadius] at hh ⊢
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    nlinarith only [hh,hkr]

private theorem upper_four_slab_bound {lower upper j n : ℕ}
    (hl : lower = 2 ∨ lower = 3) (hu : upper = 3 ∨ upper = 4)
    (hk : 1000 ≤ j+2) (hlo : lower*(j+2) ≤ n) (hhi : n ≤ upper*(j+2))
    {θ : ℝ} (hS : 0 < sin θ) (hC : 0 ≤ cos θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2)
    {ratio margin : ℚ} (hr : ratio = if upper = 3 then 862501/10^6 else 995930/10^6)
    (hcost : upperFourCost lower upper ratio upperFourSubtract + margin ≤ 54/55) :
    (margin:ℝ) < scaledOriginalDeterminant (j+2) n θ := by
  let q := coarseOriginalLedger 0
  have hq := coarseOriginalLedger_zero 0
  have hx : upper ≤ 4 := by omega
  have hl' : 0 < lower := by omega
  have hn : 0 < n := (Nat.mul_pos hl' (by omega : 0 < j+2)).trans_le hlo
  have hn4 := hhi.trans (Nat.mul_le_mul_right (j+2) hx)
  have hsize : 10000 ≤ 10*(j+2) := by omega
  have hsize48 : 10*(j+2) ≤ 48*(j+2) := Nat.mul_le_mul_right _ (by decide)
  have hhi10 := hn4.trans (Nat.mul_le_mul_right (j+2) (by decide : 4 ≤ 10))
  have hUV := slab_angle_at_upper_row hhi10 hU
  have hkn : j+2 ≤ n := (show j+2 ≤ lower*(j+2) by simpa using Nat.mul_le_mul_right (j+2) hl').trans hlo
  have hd := originalProbability_spec (show 2 ≤ j+2 by omega)
  have hcap : (upperFourRadius:ℝ)/((j+2:ℕ)*sin θ) ≤ (ratio:ℝ) := by
    have h := upper_four_scale hu hk hhi hS hU
    rw [hr]
    split_ifs at h ⊢ <;> push_cast at h ⊢ <;> exact h
  have hr0 : (0:ℝ) ≤ (ratio:ℝ) := by rw [hr]; split_ifs <;> norm_num
  have lim : originalScaledPrincipal j θ - (upperFourCost lower upper ratio upperFourSubtract:ℝ) ≤
      scaledOriginalDeterminant (j+2) n θ := by
    apply determinant_of_window_errors hS (original_angular_window_limit (by omega) hS hC)
    apply Eventually.of_forall
    intro M
    let A := symmetricPoleWindow M
    have h₁ := principal_bin_head_tail hd hsize hsize48 hlo hS hUV A
      (by decide : 0 < linearScale) upperFourLinear q upper_four_linear_zero hq
      (fun N i _ => upper_four_linear_of_spec (N:=N) hd hk hn hn4 hS hU A 0) upper_four_recurrence
    change doubledPrincipalError j n (originalProbability (j+2)) A θ < principalHeadEstimate lower q at h₁
    have h₂ := (upper_four_nonprincipal_head hd hk hx hhi hl' hlo hS hU A).trans
      (nonprincipal_head_le_coarse lower (by omega : 0 < upper) (by omega : upper ≤ 48) q)
    have h₃ := upper_four_regular_head hd hk hx hhi hl' hlo hS hU A
    have hm := (upper_four_multiple_head hd hk hx hhi hl' hlo (t:=n+1-(j+2)) (by omega) hS hU hcap A).trans
      (mul_le_mul_of_nonneg_left (upper_four_multiple_head_cost lower upper (by omega) (by omega)) hr0)
    have h₄ := (cutoff_jump_split hd (by omega) hkn hS A).trans (add_le_add
      (upper_four_single_head hd hk hl hlo hn4 hS hU A) hm)
    have he := finite_determinant_against_row hd (by omega) hkn M hS
    have hp := principal_row_discrepancy M j n (originalProbability (j+2)) hS
    dsimp only [A] at h₁ h₂ h₃ h₄
    dsimp only at he ⊢
    unfold upperFourCost
    push_cast
    rw [coarse_principal_cost_cast]
    dsimp only [q] at h₁ h₂
    simp only [Nat.cast_add, Nat.cast_ofNat] at he hp
    linarith only [he,hp,h₁,h₂,h₃,h₄]
  have base := original_scaled_principal_low hsize le_rfl hS hUV
  have budget := (Rat.cast_le (K:=ℝ)).mpr hcost
  push_cast at budget
  linarith only [base,budget,lim]

/-- Positive determinant for the actual two rows in both low aspect bands at cutoff at least 1000. -/
theorem original_small_aspect_determinant_at_1000 {n k : ℕ} (hk : 1000 ≤ k)
    (hlo : 2*k ≤ n) (hhi : n ≤ 4*k) {θ : ℝ} (hS : 0 < sin θ) (hC : 0 ≤ cos θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) : 64071/10^6 < scaledOriginalDeterminant k n θ := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
  by_cases h : n ≤ 3*(j+2)
  · have bound := upper_four_slab_bound (Or.inl rfl) (Or.inl rfl) hk hlo h hS hC hU
        rfl upper_four_cost_margins.1
    norm_num at bound ⊢
    linarith only [bound]
  · have bound := upper_four_slab_bound (Or.inr rfl) (Or.inr rfl) hk
      (show 3*(j+2) ≤ n by omega) hhi hS hC hU rfl upper_four_cost_margins.2
    norm_num at bound ⊢
    exact bound

#check @original_small_aspect_determinant_at_1000
#check @upper_four_old_subtraction_insufficient
#print axioms original_small_aspect_determinant_at_1000
#print axioms upper_four_old_subtraction_insufficient
end RepositoryQuotientAudit
