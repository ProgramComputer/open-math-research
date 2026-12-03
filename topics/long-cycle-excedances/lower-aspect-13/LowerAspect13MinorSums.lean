import LowerAspect13MinorCertificate
import LowerAspect13MinorMath
import RepositoryFourierPairedRows

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances OpenMathResearch.IntermediateMinorPoles
open Real Finset

open private odd_pole_norm_square from RepositoryWideResidues
open private height_size from IntermediateMinorGeometry

private theorem minor_cap_nonneg_at {sizeFloor aspect labels : ℕ} {b : Box}
    (hb : Box.checksAt sizeFloor aspect labels b = true) {i : ℕ} (hi : i < labels) : 0 ≤ (b.minorCapAt i sizeFloor aspect:ℝ) := by
  by_cases hp : b.possiblyEnclosed i
  · exact (exp_pos _).le.trans (minor_exp_cap_at hi hb hp)
  · simp [Box.minorCapAt,hp]

private theorem minor_caps_for_box_at {n k sizeFloor aspect labels : ℕ} {s R : ℝ} {b : Box}
    (hn : sizeFloor ≤ n) (ha : aspect*k ≤ n)
    (label : ∀ {i : ℕ} {r W : ℝ}, 0 < r → 0 < W →
      r^2=s^2+π^2 → W^2=s^2+(((3+2*i:ℕ):ℝ)*π)^2 →
      W ≤ (1+3/(k:ℝ))*r → 1 ≤ (n:ℝ)*(π/r)^2 → i < labels)
    (hs : 0 < s) (hb : b.Admissible) (hbox : b.Contains k s) (hcheck : Box.checksAt sizeFloor aspect labels b = true)
    (hcap : R ≤ (1+3/(k:ℝ))*‖fourierRowPole s 0‖)
    (hm : 1 ≤ (n:ℝ)*(π/‖fourierRowPole s 0‖)^2) :
    OriginalMinorPoleCaps n k s R (b.sumMinorCapsAt sizeFloor aspect labels:ℝ) (b.sumWeightedMinorCapsAt sizeFloor aspect labels:ℝ) := by
  intro I p r w T u henc
  have hr2 : r^2 = s^2+π^2 := by
    change ‖coherentPole s 0‖^2 = s^2+π^2
    simp [odd_pole_norm_square]
  have hr : 0 < r := by nlinarith [sq_nonneg s,norm_nonneg p,sq_pos_of_pos pi_pos]
  have hlabels : I ⊆ range labels := by
    intro i hi
    apply mem_range.mpr
    have hw : ‖w i‖^2=s^2+(((3+2*i:ℕ):ℝ)*π)^2 := by
      change ‖coherentPole s ((i+1:ℕ):ℤ)‖^2 = _
      rw [odd_pole_norm_square]
      push_cast
      ring
    exact label hr (hr.trans_le (principal_radius_le_minor s i))
      hr2 hw ((henc i hi).trans hcap) hm
  let f (i : ℕ) := (r/‖w i‖)^n * ‖T (w i)/T p‖
  have hf (i : ℕ) (hi : i ∈ I) : f i ≤ (b.minorCapAt i sizeFloor aspect:ℝ) :=
    minor_ratio_at hn ha (mem_range.mp (hlabels hi)) hb hs hbox hcheck
      ((henc i hi).trans hcap) hm
  have hcap₀ (i : ℕ) (hi : i ∈ range labels) : 0 ≤ (b.minorCapAt i sizeFloor aspect:ℝ) :=
    minor_cap_nonneg_at hcheck (mem_range.mp hi)
  have hplain : (∑ i ∈ I, f i) ≤ (b.sumMinorCapsAt sizeFloor aspect labels:ℝ) := by
    unfold Box.sumMinorCapsAt
    rw [Rat.cast_sum]
    exact (sum_le_sum hf).trans
      (sum_le_sum_of_subset_of_nonneg hlabels (fun i hi _ => hcap₀ i hi))
  have hweight : (∑ i ∈ I, (2*(i+1:ℕ)+1:ℝ)*f i) ≤ (b.sumWeightedMinorCapsAt sizeFloor aspect labels:ℝ) := by
    have h := (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hf i hi)
      (show (0:ℝ) ≤ 2*(i+1:ℕ)+1 by positivity))).trans
      (sum_le_sum_of_subset_of_nonneg hlabels (fun i hi _ =>
        mul_nonneg (show (0:ℝ) ≤ 2*(i+1:ℕ)+1 by positivity) (hcap₀ i hi)))
    have he : (∑ i ∈ range labels, (2*(i+1:ℕ)+1:ℝ)*(b.minorCapAt i sizeFloor aspect:ℝ)) =
        (b.sumWeightedMinorCapsAt sizeFloor aspect labels:ℝ) := by
      unfold Box.sumWeightedMinorCapsAt
      push_cast
      apply sum_congr rfl
      intro i _
      ring
    exact h.trans_eq he
  have hcontrast (i : ℕ) (_hi : i ∈ I) :
      ‖(r:ℂ)/w i-((s/r:ℝ):ℂ)‖ ≤ (2*(i+1:ℕ)+1:ℝ)*(π/r) := by
    have h := original_fourier_contrast_weight hr hr2 ((i+1:ℕ):ℤ)
    simpa only [w,Int.cast_natCast,abs_of_nonneg (show (0:ℝ) ≤ 2*(i+1:ℕ)+1 by positivity)]
      using h
  exact normalized_minor_residue_sums_at (n:=n) hr.le (div_pos pi_pos hr).le (s/r:ℝ) w
    (fun i => T (w i)) (T p) I (fun i _ => principal_radius_le_minor s i)
    (fun i _ => hr.trans_le (principal_radius_le_minor s i)) hcontrast hplain hweight

/-- Two minor residue caps on the same lower-size circle fit the joint
normalized error inequality together with the uniform boundary caps. -/
theorem original_minor_caps_of_certificates {n k sizeFloor aspect labels : ℕ} {s R : ℝ}
    (hn : sizeFloor ≤ n) (hN : n < 10000) (hk : 8 ≤ k) (ha : aspect*k ≤ n)
    (label : ∀ {i : ℕ} {r W : ℝ}, 0 < r → 0 < W →
      r^2=s^2+π^2 → W^2=s^2+(((3+2*i:ℕ):ℝ)*π)^2 →
      W ≤ (1+3/(k:ℝ))*r → 1 ≤ (n:ℝ)*(π/r)^2 → i < labels)
    (checked : 5 ≤ s →
      ∃ b : Box, b.Admissible ∧ b.Contains k s ∧ Box.checksAt sizeFloor aspect labels b = true)
    (hs : 0 ≤ s) (hcap : R ≤ (1+3/(k:ℝ))*‖fourierRowPole s 0‖)
    (hm : 1 ≤ (n:ℝ)*(π/‖fourierRowPole s 0‖)^2) :
    ∃ M₀ M₁ : ℝ, OriginalMinorPoleCaps n k s R M₀ M₁ ∧
      0 ≤ M₀+1/5 ∧ 0 ≤ M₁+2/5 ∧
      M₀+1/5 ≤ 1/2 ∧ (M₀+1/5)^2+(M₁+2/5)^2 < 1 := by
  let r := ‖fourierRowPole s 0‖
  have hr2 : r^2 = s^2+π^2 := by
    change ‖coherentPole s 0‖^2 = s^2+π^2
    simp [odd_pole_norm_square]
  have hr : 0 < r := by nlinarith [sq_nonneg s,norm_nonneg (fourierRowPole s 0),sq_pos_of_pos pi_pos]
  by_cases hlo : 5 ≤ s
  · obtain ⟨b,hb,hbox,hcheck⟩ := checked hlo
    have hB := minor_caps_for_box_at hn ha label (by linarith only [hlo]) hb hbox hcheck hcap hm
    have h₀ : 0 ≤ (b.sumMinorCapsAt sizeFloor aspect labels:ℝ) := by
      unfold Box.sumMinorCapsAt
      rw [Rat.cast_sum]
      exact sum_nonneg (fun i hi => minor_cap_nonneg_at hcheck (mem_range.mp hi))
    have h₁ : 0 ≤ (b.sumWeightedMinorCapsAt sizeFloor aspect labels:ℝ) := by
      unfold Box.sumWeightedMinorCapsAt
      push_cast
      exact sum_nonneg (fun i hi => mul_nonneg (by positivity)
        (minor_cap_nonneg_at hcheck (mem_range.mp hi)))
    have hjoint := Box.joint_of_checkAt hcheck
    exact ⟨_,_,hB,by linarith only [h₀],by linarith only [h₁],
      by linarith only [hjoint.1],by simpa only [add_comm] using hjoint.2⟩
  · refine ⟨0,0,?_,by norm_num,by norm_num,by norm_num,by norm_num⟩
    intro I p r' w T u henc
    have he : I = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hw : ‖w i‖^2=s^2+(((3+2*i:ℕ):ℝ)*π)^2 := by
        change ‖coherentPole s ((i+1:ℕ):ℤ)‖^2 = _
        rw [odd_pole_norm_square]
        push_cast
        ring
      have bad := minor_box_domain hN hk
        hs hr (hr.trans_le (principal_radius_le_minor s i)) hr2 hw ((henc i hi).trans hcap) hm
      exact hlo bad.1
    simp [he]

theorem original_lower_aspect13_minor_caps {n k : ℕ} {s R : ℝ}
    (hn : 251 ≤ n) (hN : n < 1000) (hk : 13 ≤ k) (ha : 13*k ≤ n) (hu : n ≤ 20*k)
    (hs : 0 ≤ s) (hcap : R ≤ (1+3/(k:ℝ))*‖fourierRowPole s 0‖)
    (hm : 1 ≤ (n:ℝ)*(π/‖fourierRowPole s 0‖)^2) :
    ∃ M₀ M₁ : ℝ, OriginalMinorPoleCaps n k s R M₀ M₁ ∧
      0 ≤ M₀+1/5 ∧ 0 ≤ M₁+2/5 ∧
      M₀+1/5 ≤ 1/2 ∧ (M₀+1/5)^2+(M₁+2/5)^2 < 1 := by
  apply original_minor_caps_of_certificates (labels:=5) hn (by omega) (by omega) ha
    (lower_aspect13_minor_label hk hu) _ hs hcap hm
  intro hlo
  let r := ‖fourierRowPole s 0‖
  have hr2 : r^2 = s^2+π^2 := by
    change ‖coherentPole s 0‖^2 = s^2+π^2
    simp [odd_pole_norm_square]
  have hr : 0 < r := by nlinarith [sq_nonneg s,norm_nonneg (fourierRowPole s 0),sq_pos_of_pos pi_pos]
  have hsize := height_size hr hr2 hm
  have hn' : (n:ℝ) ≤ 999 := by exact_mod_cast (show n ≤ 999 by omega)
  have hπ : π ≤ (22/7:ℝ) := by linarith only [pi_lt_d6]
  have hhi : s ≤ 100 := by
    apply le_of_sq_le_sq _ (by norm_num)
    have h := mul_le_mul_of_nonneg_right hn' (sq_nonneg π)
    have hπsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pi_pos.le hπ 2)
      (by norm_num : (0:ℝ) ≤ 998)
    nlinarith only [hsize,h,hπsq]
  exact lower_aspect13_checked_box hk (by omega) hlo hhi

#print axioms original_minor_caps_of_certificates
#print axioms original_lower_aspect13_minor_caps
end RepositoryQuotientAudit
