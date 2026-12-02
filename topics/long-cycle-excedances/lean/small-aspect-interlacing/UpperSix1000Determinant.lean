import SmallAspectCutoffCosts
import UpperSix1000PoleCosts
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
open private upper_six_1000_star_bound from UpperSix1000Envelope

private def middleSixSingleInnerShape (lower : ℕ) : ℚ := (((lower-1:ℕ):ℚ)-1/1000)/960

private def upperSix1000SingleCost (lower : ℕ) : ℚ :=
  regularBinWeightRat lower 4 * ((cutoffMassNat (1/960):ℚ)/linearScale) *
    (228/256) / upperSix1000Radius^2

private def upperSix1000MultipleCost (lower upper : ℕ) (subtraction : ℕ → ℕ) : ℚ :=
  ∑ b ∈ range 241, if 4*(lower-1) < b ∧ b+5 ≤ 5*upper then
    upperSix1000Radius * upper / (6/5) *
      (((upperSix1000Ledger b : ℚ) - (coarseLift*subtraction b : ℕ)) / linearScale) *
      ((coarseZerothTable (coarseShapeIndex (coarseBinY lower upper b)) : ℚ) /
        linearScale)
    else 0

private def upperSix1000Cost (lower upper : ℕ) (ratio : ℚ) (subtraction : ℕ → ℕ) : ℚ :=
  let q := upperSix1000Ledger
  coarsePrincipalCost lower q + coarseNonprincipalHead lower upper q +
    upperSix1000RegularCost lower upper + (upperSix1000SingleCost lower + ratio * upperSix1000MultipleCost lower upper subtraction)

private theorem upper_six_1000_cost_margins :
    upperSix1000Cost 4 5 (903697/10^6) upperSix1000Subtract + 197803/10^6 ≤ 54/55 ∧
    upperSix1000Cost 5 6 (989950/10^6) upperSix1000Subtract + 549871/10^6 ≤ 54/55 := by
  constructor <;> decide +kernel

private theorem upper_six_1000_single_head {n k lower : ℕ} {d : ℕ → ℝ}
    (hd : Spec k d) (hk : 1000 ≤ k) (hl : lower = 4 ∨ lower = 5)
    (hlo : lower*k ≤ n) (hhi : n ≤ 6*k) {θ : ℝ} (hS : 0 < sin θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) (A : Finset ℤ) :
    singleCutoffPrimitiveCost k n d θ A ≤ (upperSix1000SingleCost lower : ℝ) := by
  have hI : (middleSixSingleInnerShape lower:ℝ) =
      ((((lower-1:ℕ):ℝ)-1/(1000:ℝ))*(6/5)/(192*(6:ℝ))) := by
    dsimp only [middleSixSingleInnerShape]
    push_cast
    ring
  have ho : (0:ℝ) < 1/960 := by norm_num
  have hog : (1:ℝ) ≤ 3*(1/960)*(2*((31:ℕ):ℝ)+1)^2 := by norm_num
  have hi : 0 < (middleSixSingleInnerShape lower:ℝ) ∧ 1 ≤ 3*(middleSixSingleInnerShape lower:ℝ)*63^2 := by
    rcases hl with rfl | rfl <;> norm_num [middleSixSingleInnerShape]
  have hc : linearShape 1000 4 6 ≤ middleSixSingleInnerShape lower := by
    rcases hl with rfl | rfl <;> norm_num [linearShape,rationalDegreeFloor,middleSixSingleInnerShape]
  have hp : 0 < linearShape 1000 4 6 := by norm_num [linearShape,rationalDegreeFloor]
  have hstar := (Nat.add_le_add (linear_head_antitone hp.le hc)
    (linear_half_tail_antitone hp hc)).trans upper_six_1000_star_bound
  have hStarReal : (cutoffStarNat (middleSixSingleInnerShape lower):ℝ)/linearScale ≤ (228/256:ℝ) := by
    apply (div_le_iff₀ (by norm_num [linearScale])).mpr
    calc
      _ ≤ (((228*(linearScale/256)):ℕ):ℝ) := by exact_mod_cast hstar
      _ = (228/256:ℝ)*(linearScale:ℝ) := by norm_num [linearScale]
  have hq : ((1/960:ℚ):ℝ) = (1/960:ℝ) := by norm_num
  have hm : (∑ a ∈ A, oddBinKernel (1/960) a) ≤ (cutoffMassNat (1/960):ℝ)/linearScale := by
    apply (all_pole_zeroth_moment ho 31 hog A).trans
    simpa only [hq] using cutoff_mass_rounding (1/960)
  have hv (a : ℤ) := (cutoff_star_rounding A a hi.1 hi.2).trans hStarReal
  have hO : (1/960:ℝ) = (6/5)/(192*(6:ℝ)) := by norm_num
  rw [hO] at hm
  simp_rw [hI] at hv
  have h := single_cutoff_primitive_lattice_from_two hd (by decide : 193 ≤ 1000) hk
    (by omega : 2 ≤ lower) hlo (by norm_num : 0 < (6:ℝ)) (by exact_mod_cast hhi)
    (by norm_num : (0:ℝ) ≤ 6/5) hS hU (by norm_num [upperSix1000Radius] : 0 < (upperSix1000Radius:ℝ))
    (upper_six_1000_radius_le hk hhi hS hU)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 228/256) A hm hv
  unfold upperSix1000SingleCost
  push_cast
  rw [cast_regularBinWeightRat]
  exact h

private theorem upper_six_1000_multiple_head_cost (lower upper : ℕ) (hu : 0 < upper) (hx : upper ≤ 68) :
    upperSix1000MultipleHead lower upper ≤ (upperSix1000MultipleCost lower upper upperSix1000Subtract : ℝ) := by
  unfold upperSix1000MultipleHead upperSix1000MultipleCost
  dsimp only
  rw [Rat.cast_sum]
  apply sum_le_sum
  intro b hb
  by_cases h : 4*(lower-1)<b ∧ b+5≤5*upper
  · simp only [if_pos h]
    push_cast
    have hbg := rounded_gap_nonnegative (by decide : 0<linearScale)
      upperSix1000Linear (upperSix1000Ledger) (upper_six_1000_ledger_zero) upper_six_1000_recurrence
      (show 0<b by omega) (show b≤240 by have := mem_range.mp hb; omega)
    have hgap : (0:ℝ) ≤ upperSix1000Ledger b-(upperSix1000Linear b:ℝ) := sub_nonneg.mpr (by exact_mod_cast hbg)
    have hsub : (upperSix1000Ledger b:ℝ)-(upperSix1000Linear b:ℝ) ≤
        (upperSix1000Ledger b:ℝ)-(coarseLift:ℝ)*upperSix1000Subtract b := by
      apply sub_le_sub_left
      exact_mod_cast upper_six_1000_subtract_le b
    have hm := (coarse_bin_moments lower upper b hu hx).1
    have hw : (0:ℝ) ≤ upperSix1000Radius * (upper:ℝ) / (6/5) :=
      div_nonneg (mul_nonneg (by norm_num [upperSix1000Radius]) (Nat.cast_nonneg _)) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hm (mul_nonneg hw (div_nonneg hgap (by positivity)))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hsub (by positivity)) hw) (by positivity))
  · simp [h]

private theorem upper_six_1000_scale {k n upper : ℕ} (hu : upper = 5 ∨ upper = 6)
    (hk : 1000 ≤ k) (hhi : n ≤ upper*k) {θ : ℝ} (hS : 0 < sin θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) :
    (upperSix1000Radius:ℝ)/((k:ℝ)*sin θ) ≤
      if upper = 5 then 903697/10^6 else 989950/10^6 := by
  have hkr : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have hnr : (n:ℝ) ≤ (upper:ℝ)*k := by exact_mod_cast hhi
  have hks : 0 < (k:ℝ)*sin θ := by positivity
  have h := hU.trans (mul_le_mul_of_nonneg_right hnr (sq_nonneg _))
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ (k:ℝ) by positivity)
  rw [div_le_iff₀ hks]
  rcases hu with rfl | rfl
  · norm_num [upperSix1000Radius] at hh ⊢
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    nlinarith only [hh,hkr]
  · norm_num [upperSix1000Radius] at hh ⊢
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    nlinarith only [hh,hkr]

private theorem upper_six_1000_slab_bound {lower upper j n : ℕ}
    (hl : lower = 4 ∨ lower = 5) (hu : upper = 5 ∨ upper = 6)
    (hk : 1000 ≤ j+2) (hlo : lower*(j+2) ≤ n) (hhi : n ≤ upper*(j+2))
    {θ : ℝ} (hS : 0 < sin θ) (hC : 0 ≤ cos θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2)
    {ratio margin : ℚ} (hr : ratio = if upper = 5 then 903697/10^6 else 989950/10^6)
    (hcost : upperSix1000Cost lower upper ratio upperSix1000Subtract + margin ≤ 54/55) :
    (margin:ℝ) < scaledOriginalDeterminant (j+2) n θ := by
  let q := upperSix1000Ledger
  have hq := upper_six_1000_ledger_zero
  have hx : upper ≤ 6 := by omega
  have hl' : 0 < lower := by omega
  have hn : 0 < n := (Nat.mul_pos hl' (by omega : 0 < j+2)).trans_le hlo
  have hn6 := hhi.trans (Nat.mul_le_mul_right (j+2) hx)
  have hsize : 10000 ≤ 10*(j+2) := by omega
  have hsize48 : 10*(j+2) ≤ 48*(j+2) := Nat.mul_le_mul_right _ (by decide)
  have hhi10 := hn6.trans (Nat.mul_le_mul_right (j+2) (by decide : 6 ≤ 10))
  have hUV := slab_angle_at_upper_row hhi10 hU
  have hkn : j+2 ≤ n := (show j+2 ≤ lower*(j+2) by simpa using Nat.mul_le_mul_right (j+2) hl').trans hlo
  have hd := originalProbability_spec (show 2 ≤ j+2 by omega)
  have hcap : (upperSix1000Radius:ℝ)/((j+2:ℕ)*sin θ) ≤ (ratio:ℝ) := by
    have h := upper_six_1000_scale hu hk hhi hS hU
    rw [hr]
    split_ifs at h ⊢ <;> push_cast at h ⊢ <;> exact h
  have hr0 : (0:ℝ) ≤ (ratio:ℝ) := by rw [hr]; split_ifs <;> norm_num
  have lim : originalScaledPrincipal j θ - (upperSix1000Cost lower upper ratio upperSix1000Subtract:ℝ) ≤
      scaledOriginalDeterminant (j+2) n θ := by
    apply determinant_of_window_errors hS (original_angular_window_limit (by omega) hS hC)
    apply Eventually.of_forall
    intro M
    let A := symmetricPoleWindow M
    have h₁ := principal_bin_head_tail hd hsize hsize48 hlo hS hUV A
      (by decide : 0 < linearScale) upperSix1000Linear q upper_six_1000_linear_zero hq
      (fun N i _ => upper_six_1000_linear_of_spec (N:=N) hd hk hn hn6 hS hU A 0) upper_six_1000_recurrence
    change doubledPrincipalError j n (originalProbability (j+2)) A θ < principalHeadEstimate lower q at h₁
    have h₂ := (upper_six_1000_nonprincipal_head hd hk hx hhi hl' hlo hS hU A).trans
      (nonprincipal_head_le_coarse lower (by omega : 0 < upper) (by omega : upper ≤ 68) q)
    have h₃ := upper_six_1000_regular_head hd hk hx hhi hl' hlo hS hU A
    have hm := (upper_six_1000_multiple_head hd hk hx hhi hl' hlo (t:=n+1-(j+2)) (by omega) hS hU hcap A).trans
      (mul_le_mul_of_nonneg_left (upper_six_1000_multiple_head_cost lower upper (by omega) (by omega)) hr0)
    have h₄ := (cutoff_jump_split hd (by omega) hkn hS A).trans (add_le_add
      (upper_six_1000_single_head hd hk hl hlo hn6 hS hU A) hm)
    have he := finite_determinant_against_row hd (by omega) hkn M hS
    have hp := principal_row_discrepancy M j n (originalProbability (j+2)) hS
    dsimp only [A] at h₁ h₂ h₃ h₄
    dsimp only at he ⊢
    unfold upperSix1000Cost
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
theorem original_middle_aspect_determinant_at_1000 {n k : ℕ} (hk : 1000 ≤ k)
    (hlo : 4*k ≤ n) (hhi : n ≤ 6*k) {θ : ℝ} (hS : 0 < sin θ) (hC : 0 ≤ cos θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) : 197803/10^6 < scaledOriginalDeterminant k n θ := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
  by_cases h : n ≤ 5*(j+2)
  · have bound := upper_six_1000_slab_bound (Or.inl rfl) (Or.inl rfl) hk hlo h hS hC hU
        rfl upper_six_1000_cost_margins.1
    norm_num at bound ⊢
    exact bound
  · have bound := upper_six_1000_slab_bound (Or.inr rfl) (Or.inr rfl) hk
      (show 5*(j+2) ≤ n by omega) hhi hS hC hU rfl upper_six_1000_cost_margins.2
    norm_num at bound ⊢
    linarith only [bound]

#check @original_middle_aspect_determinant_at_1000
#print axioms original_middle_aspect_determinant_at_1000
end RepositoryQuotientAudit
