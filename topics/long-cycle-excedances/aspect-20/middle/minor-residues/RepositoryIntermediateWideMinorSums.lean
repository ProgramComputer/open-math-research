import IntermediateMinorDensity
import IntermediateMinorGeometry
import IntermediateMinorChord
import SmallResidueMass

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances OpenMathResearch.IntermediateMinorPoles Real Finset

open private odd_pole_norm_square from RepositoryWideResidues

/-- Pointwise normalized original residue on the wider intermediate circle. -/
theorem original_intermediate_minor_ratio_from_boxes {n k i sizeFloor aspect decay : ℕ}
    (hn : sizeFloor ≤ n) (hN : n < 10000) (hk : 8 ≤ k) (ha : aspect*k ≤ n)
    (choose : ∀ {s : ℝ}, 5 ≤ s → s ≤ 315 →
      ∃ b : Box, b.Admissible ∧ b.Contains k s ∧ b.checkAt sizeFloor aspect decay = true)
    {s : ℝ} (hs : 0 ≤ s)
    (hcap : ‖coherentPole s ((i+1:ℕ):ℤ)‖ ≤ (1+3/(k:ℝ))*‖coherentPole s 0‖)
    (hsine : 1 ≤ (n:ℝ)*(π/‖coherentPole s 0‖)^2) :
    let p := coherentPole s 0
    let w := coherentPole s ((i+1:ℕ):ℤ)
    let T := seriesValue (coherentTilt k (-exp (-s)))
    (‖p‖/‖w‖)^n * ‖T w/T p‖ ≤ exp (-(decay:ℝ)*((i+1:ℕ):ℝ)) := by
  intro principal pole T
  let r := ‖principal‖
  let W := ‖pole‖
  let p : ℕ := 3+2*i
  have hrR : r^2 = s^2+π^2 := by
    dsimp only [r,principal]
    simp [odd_pole_norm_square]
  have hWR : W^2 = s^2+((p:ℝ)*π)^2 := by
    dsimp only [W,pole,p]
    rw [odd_pole_norm_square]
    push_cast
    ring
  have hr : 0 < r := by
    nlinarith [norm_nonneg principal,sq_nonneg s,sq_pos_of_pos pi_pos]
  have hrW : r ≤ W := principal_radius_le_minor s i
  have hW : 0 < W := hr.trans_le hrW
  obtain ⟨hlo,hhi,hi⟩ := minor_box_domain (i:=i) hN hk hs hr hW hrR hWR hcap hsine
  obtain ⟨b,bd,bs,hcert⟩ := choose hlo hhi
  have hs₀ : 0 < s := by linarith only [hlo]
  have hsize := box_size_at hn ha bs hr hrR hsine
  have hsupport := box_support bd bs hW hrR hWR hcap
  have hsQ : (p:ℚ)^2-1 ≤ b.support := by
    apply (Rat.cast_le (K:=ℝ)).mp
    simpa only [Rat.cast_sub,Rat.cast_pow,Rat.cast_natCast,Rat.cast_one] using hsupport
  have budget := (Box.budgetAt_of_check hcert hi) hsQ
  have budgetR : (b.chord p:ℝ)-(b.geometricAt p sizeFloor aspect:ℝ) < -(decay:ℝ)*((i+1:ℕ):ℝ) := by
    have h := (Rat.cast_lt (K:=ℝ)).mpr budget
    push_cast at h ⊢
    exact h
  have hp : 1 ≤ p := by dsimp [p]; omega
  have radial := box_radial_at (sizeFloor := sizeFloor) (aspect := aspect) hp hs hr hW hrR hWR bs.2.2.2 hsize
  let C := (1+(b.verticalSq p:ℝ))^(b.kHi/2)
  have hC := box_vertical bd bs hW hrR hWR hcap
  have hC₀ : 0 ≤ C := (pow_nonneg (div_nonneg hW.le hs₀.le) _).trans hC
  let D := ∑' a : ℕ, poissonTerm (k-1) (s*(a+1:ℕ))
  have hD₀ : 0 ≤ D := by
    apply tsum_nonneg
    intro a
    unfold poissonTerm
    positivity
  have hD : D ≤ (b.density:ℝ) := gamma_mesh_le_box_density bd bs
  have hπ : π ≤ (22/7:ℝ) := by linarith only [pi_lt_d6]
  have hp₁ : 0 ≤ (p:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hp)
  have hch := intermediate_minor_log_chord (k:=k) (i:=i) hs₀ hC
  have hdom : ‖wideLogNumerator k s pole-wideLogNumerator k s principal‖ ≤ (b.chord p:ℝ) := by
    apply hch.trans
    have H := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hπ hp₁) hD hD₀ (by positivity)) hC₀
    have hcast : (b.chord p:ℝ) = (22/7:ℝ)*((p:ℝ)-1)*(b.density:ℝ)*C := by
      unfold Box.chord Box.upperPi C
      push_cast
      rfl
    rw [hcast]
    exact H
  have hl (w : ℂ) : T w = Complex.exp (wideLogNumerator k s w) :=
    seriesValue_original_coherentTilt (by omega) _ _
  have htilt : ‖T pole/T principal‖ ≤ exp (b.chord p:ℝ) := by
    rw [hl,hl,←Complex.exp_sub,Complex.norm_exp]
    exact exp_le_exp.mpr ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hdom))
  apply (mul_le_mul radial htilt (norm_nonneg _) (exp_pos _).le).trans
  rw [←exp_add]
  exact exp_le_exp.mpr (by linarith only [budgetR])

/-- Pointwise normalized original residue on the wider intermediate circle. -/
theorem original_intermediate_wide_minor_ratio {n k i : ℕ}
    (hn : 251 ≤ n) (hN : n < 10000) (hk : 8 ≤ k) (ha : 20*k ≤ n)
    {s : ℝ} (hs : 0 ≤ s)
    (hcap : ‖coherentPole s ((i+1:ℕ):ℤ)‖ ≤ (1+3/(k:ℝ))*‖coherentPole s 0‖)
    (hsine : 1 ≤ (n:ℝ)*(π/‖coherentPole s 0‖)^2) :
    let p := coherentPole s 0
    let w := coherentPole s ((i+1:ℕ):ℤ)
    let T := seriesValue (coherentTilt k (-exp (-s)))
    (‖p‖/‖w‖)^n * ‖T w/T p‖ ≤ exp (-3*((i+1:ℕ):ℝ)) :=
  original_intermediate_minor_ratio_from_boxes (decay := 3) hn hN hk ha
    (checked_box hk (show k ≤ 499 by omega)) hs hcap hsine

/-- Original old-row and signed successor residue sums on the widened circle
throughout the intermediate size band. -/
theorem original_intermediate_wide_minor_sums {n k : ℕ}
    (hn : 251 ≤ n) (hN : n < 10000) (hk : 8 ≤ k) (ha : 20*k ≤ n)
    {s R : ℝ} (hs : 0 ≤ s) (I : Finset ℕ) :
    let p := coherentPole s 0
    let r := ‖p‖
    let w := fun i : ℕ => coherentPole s ((i+1:ℕ):ℤ)
    let T := seriesValue (coherentTilt k (-exp (-s)))
    let u := fun i => (T (w i)/(‖T p‖:ℂ))*((r:ℂ)/w i)^(n+1)
    R ≤ (1+3/(k:ℝ))*r → 1 ≤ (n:ℝ)*(π/r)^2 → (∀ i ∈ I, ‖w i‖ ≤ R) →
    ‖∑ i ∈ I, u i‖ ≤ 1/12 ∧ ‖∑ i ∈ I, ((r:ℂ)/w i-(s/r:ℝ))*u i‖ ≤ (π/r)/4 := by
  intro p r w T u hcap hm henc
  have hr2 : r^2=s^2+π^2 := by
    change ‖numeratorPole s 0‖^2 = s^2+π^2
    simpa only [Int.cast_zero,mul_zero,zero_add,one_mul] using literal_pole_norm_sq s 0
  have hr : 0 < r := by nlinarith [sq_nonneg s,norm_nonneg p,sq_pos_of_pos pi_pos]
  let f (i : ℕ) := (r/‖w i‖)^n * ‖T (w i)/T p‖
  have hf (i : ℕ) (hi : i ∈ I) : f i ≤ exp (-3*((i+1:ℕ):ℝ)) :=
    original_intermediate_wide_minor_ratio hn hN hk ha hs ((henc i hi).trans hcap) hm
  have hweighted : (∑ i ∈ I, (2*(i+1:ℕ)+1:ℝ)*f i) ≤ 1/5 :=
    small_weighted_residue_sum I f hf
  have hplain : (∑ i ∈ I, f i) ≤ 1/15 := by
    have bound : (∑ i ∈ I, 3*f i) ≤ ∑ i ∈ I, (2*(i+1:ℕ)+1:ℝ)*f i := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (by unfold f; positivity)
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    rw [←mul_sum] at bound
    linarith only [bound,hweighted]
  have hc (i : ℕ) (_hi : i ∈ I) : ‖(r:ℂ)/w i-((s/r:ℝ):ℂ)‖ ≤ (2*(i+1:ℕ)+1:ℝ)*(π/r) := by
    let m : ℝ := 2*(i+1:ℕ)+1
    have hw : w i=(s:ℂ)+((m*π:ℝ):ℂ)*Complex.I := by
      dsimp only [w,m,coherentPole]; push_cast; ring
    have hm : 1 ≤ m := by
      dsimp [m]
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    rw [hw]
    exact neighbor_pole_displacement pi_pos hr hm hr2
  apply normalized_minor_residue_sums hr.le (div_pos pi_pos hr).le (s/r:ℝ) w (fun i => T (w i))
    (T p) I (fun i _ => principal_radius_le_minor s i)
    (fun i _ => hr.trans_le (principal_radius_le_minor s i)) hc
  · exact hplain.trans (by norm_num)
  · exact hweighted.trans (by norm_num)

#print axioms original_intermediate_minor_ratio_from_boxes
#print axioms original_intermediate_wide_minor_ratio
#print axioms original_intermediate_wide_minor_sums
end RepositoryQuotientAudit
