import SmallAspectMargins
import RepositoryCutoffJump
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real CycleProbability
open private cutoff_mass_rounding cutoff_star_rounding from CutoffSingleSlabs
open private cast_regularBinWeightRat from CoarseBinHeads

theorem small_aspect_single_of_spec_of_slab_size {lower n k : ℕ} (hl : lower = 2 ∨ lower = 3)
    {d : ℕ → ℝ} (hd : Spec k d) (hsize : 10000 ≤ linearSlabX 0*k) (hlo : lower*k ≤ n)
    (hhi : n ≤ linearSlabX 0*k) {θ : ℝ} (hS : 0 < sin θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) (A : Finset ℤ) :
    singleCutoffPrimitiveCost k n d θ A ≤ (smallAspectSingle lower : ℝ) := by
  apply le_trans _ ((Rat.cast_le (K:=ℝ)).mpr (small_aspect_lattice_single_le lower hl))
  let inner : ℚ := (((lower - 1 : ℕ) : ℚ) - 1 / (linearSlabK 0 : ℚ)) * cutoffOuterShape 0
  have hO : (cutoffOuterShape 0:ℝ) = (6/5)/(192*(linearSlabX 0:ℝ)) := by
    simp [cutoffOuterShape]
  have hI : (inner:ℝ) = ((((lower-1:ℕ):ℝ)-1/(linearSlabK 0:ℝ))*(6/5)/(192*(linearSlabX 0:ℝ))) := by
    dsimp only [inner]
    push_cast
    rw [hO]
    ring
  have ho : 0 < (cutoffOuterShape 0:ℝ) ∧ 1 ≤ 3*(cutoffOuterShape 0:ℝ)*63^2 := by
    norm_num [cutoffOuterShape,linearSlabX]
  have hi : 0 < (inner:ℝ) ∧ 1 ≤ 3*(inner:ℝ)*63^2 := by
    rcases hl with rfl | rfl <;> norm_num [inner,cutoffOuterShape,linearSlabK,linearSlabX]
  have hm := (all_pole_zeroth_moment ho.1 31
    (by simpa only [show 2*((31:ℕ):ℝ)+1=63 by norm_num] using ho.2) A).trans
      (cutoff_mass_rounding (cutoffOuterShape 0))
  have hv (a : ℤ) := cutoff_star_rounding A a hi.1 hi.2
  rw [hO] at hm
  simp_rw [hI] at hv
  obtain ⟨hk,hA⟩ := linearSlabInputs 0 hsize le_rfl hS (cutoff_virtual_angle 0 hhi hU)
  have h := single_cutoff_primitive_lattice_from_two hd (by decide : 193 ≤ linearSlabK 0) hk
    (by omega : 2 ≤ lower) hlo (by norm_num [linearSlabX] : 0 < (linearSlabX 0:ℝ))
    (by exact_mod_cast hhi) (by norm_num : (0:ℝ) ≤ 6/5) hS hU
    (by norm_num [linearSlabLower,linearSlabQuarter] : 0 < (linearSlabLower 0:ℝ)) hA
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) A hm hv
  unfold smallAspectLatticeSingle
  push_cast
  rw [cast_regularBinWeightRat]
  exact h

theorem small_aspect_single_of_spec {lower n k : ℕ} (hl : lower = 2 ∨ lower = 3)
    {d : ℕ → ℝ} (hd : Spec k d) (hn : 10000 ≤ n) (hlo : lower*k ≤ n)
    (hhi : n ≤ linearSlabX 0*k) {θ : ℝ} (hS : 0 < sin θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) (A : Finset ℤ) :
    singleCutoffPrimitiveCost k n d θ A ≤ (smallAspectSingle lower : ℝ) :=
  small_aspect_single_of_spec_of_slab_size hl hd (hn.trans hhi) hlo hhi hS hU A

theorem small_aspect_multiple_head_le (lower upper : ℕ) (q : ℕ → ℕ)
    (hq : q 0 = linearScale) (hrec : ∀ m < 240, ∑ ij ∈ antidiagonal m,
      (ij.1+1)*linearSlabTable 0 (ij.1+1)*q ij.2 ≤ (m+1)*q (m+1)*linearScale) :
    atomMultipleHeadEstimateOnRange 0 lower upper q ≤ (smallAspectMultipleCost lower upper q : ℝ) := by
  unfold atomMultipleHeadEstimateOnRange smallAspectMultipleCost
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
    have hm := (coarse_bin_moments lower (linearSlabX 0) b (by decide) (by decide)).1
    have hw : (0:ℝ) ≤ linearSlabLower 0 * (upper:ℝ) / (6/5) :=
      div_nonneg (mul_nonneg (by norm_num [linearSlabLower,linearSlabQuarter]) (Nat.cast_nonneg _)) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hm (mul_nonneg hw (div_nonneg hgap (by positivity)))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hsub (by positivity)) hw) (by positivity))
  · simp [h]

#print axioms small_aspect_single_of_spec
#print axioms small_aspect_multiple_head_le
end OpenMathResearch.LongCycleExcedances
