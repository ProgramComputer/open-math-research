import OccupationSlabBridge

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real OccupationCertificate

theorem physical_centers (q : ℤ) (hq : q ∈ signedHead 15) : (occupationPole q).natAbs ∈ centers := by
  have hh : ∀ j ∈ signedHead 15, (occupationPole j).natAbs ∈ centers := by decide
  exact hh q hq

/-- Positive and negative odd poles in the retained head give exactly two
copies of a budget indexed by the physical absolute pole. -/
theorem occupation_center_pair_sum (f : ℕ → ℝ) :
    (∑ q ∈ signedHead 15,f (occupationPole q).natAbs) = 2*(centers.map f).sum := by
  rw [physical_head_sum (fun p => f p.natAbs)]
  have h : retained = (centers.map (fun a : ℕ => -((a:ℕ):ℤ))).reverse ++
      centers.map (fun a : ℕ => (a:ℤ)) := by decide
  rw [h,List.map_append,List.sum_append,List.map_reverse,List.sum_reverse]
  simp only [List.map_map,Function.comp_def,Int.natAbs_neg,Int.natAbs_natCast]
  ring

theorem occupation_kernel_le_pos_tick (s : Slab) (a : ℤ) (g : ℚ) :
    occupationKernel s.exponent s.load s.upper g (primitiveOddNumber a) ≤
      (radialKernel s ((occupationPole a).natAbs:ℤ) g:ℝ) := by
  have h : radialKernel s ((occupationPole a).natAbs:ℤ) g=radialKernel s (occupationPole a) g := by
    simp only [radialKernel,rawKernel,Int.natCast_natAbs,Int.cast_abs,sq_abs]
  rw [h]
  exact occupation_kernel_tick s a g

theorem occupation_abs_argument (a : ℤ) : |primitiveOddNumber a| = ((occupationPole a).natAbs:ℝ) := by
  rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  simp [occupationPole,primitiveOddNumber]

theorem occupation_uniform_le_rounded (s : Slab) :
    ((∑ q ∈ signedHead 15,occupationKernel s.exponent s.load s.upper (1-1/(s.minCutoff:ℝ)) (primitiveOddNumber q))+
      2*33^3*occupationKernel s.exponent s.load s.upper (1-1/(s.minCutoff:ℝ)) 33)/2 ≤ (uniformGap s:ℝ) := by
  have hg : (s.firstLength:ℝ)=1-1/(s.minCutoff:ℝ) := by simp [Slab.firstLength]
  have hh : (∑ q ∈ signedHead 15,occupationKernel s.exponent s.load s.upper
      (1-1/(s.minCutoff:ℝ)) (primitiveOddNumber q)) ≤ ((retained.map (radialKernel s · s.firstLength)).sum:ℝ) := by
    rw [←physical_head_sum]
    push_cast
    rw [←hg]
    exact sum_le_sum (fun q _ => occupation_kernel_tick s q s.firstLength)
  have ht := occupation_kernel_tick s 16 s.firstLength
  rw [hg] at ht
  have ht' : 2*33^3*occupationKernel s.exponent s.load s.upper (1-1/(s.minCutoff:ℝ)) 33 ≤ (tail s:ℝ) := by
    unfold tail
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    norm_num [occupationPole,primitiveOddNumber,firstOmitted] at ht ⊢
    exact ht
  unfold uniformGap
  rw [Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
  exact div_le_div_of_nonneg_right (add_le_add hh ht') (by norm_num)

#print axioms occupation_center_pair_sum
#print axioms occupation_uniform_le_rounded
end OpenMathResearch.LongCycleExcedances
