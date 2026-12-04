import OccupationLinear
import OccupationCertificate

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real OccupationCertificate

def occupationPole (q : ℤ) : ℤ := 2*q+1
private def poleIndices := (List.range 32).map (fun j => (j:ℤ)-16)

theorem physical_head_sum {α : Type*} [AddCommMonoid α] (f : ℤ → α) :
    (∑ q ∈ signedHead 15, f (occupationPole q)) = (retained.map f).sum := by
  have he : poleIndices.toFinset=signedHead 15 := by decide
  have hd : poleIndices.Nodup := by decide
  have hm : poleIndices.map occupationPole=retained := by decide
  rw [←he,List.sum_toFinset _ hd,←hm,List.map_map]
  rfl

theorem physical_head_reflection {α : Type*} [AddCommMonoid α] (f : ℤ → α) :
    (retained.map (fun p => f (-p))).sum = (retained.map f).sum := by
  have h : retained.map Neg.neg=retained.reverse := by decide
  calc
    _ = ((retained.map (fun p : ℤ => -p)).map f).sum := by rw [List.map_map]; rfl
    _ = _ := by rw [h,List.map_reverse,List.sum_reverse]

theorem occupation_raw_cast (s : Slab) (a : ℤ) (g : ℚ) :
    (rawKernel s a g:ℝ) = occupationKernel s.exponent s.load s.upper g (a:ℝ) := by
  simp [rawKernel,occupationKernel]

theorem occupation_kernel_tick (s : Slab) (q : ℤ) (g : ℚ) :
    occupationKernel s.exponent s.load s.upper g (primitiveOddNumber q) ≤
      (radialKernel s (occupationPole q) g:ℝ) := by
  have h : (rawKernel s (occupationPole q) g:ℝ) ≤ (radialKernel s (occupationPole q) g:ℝ) :=
    by exact_mod_cast radial_le_kernel s (occupationPole q) g
  simpa only [occupation_raw_cast,occupationPole,Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_ofNat,
    primitiveOddNumber] using h

private def signedGapTerm (s : Slab) (a : ℤ) (g : ℚ) (q : ℤ) : ℚ :=
  if q=a then 0 else radialKernel s q g / ((q-a).natAbs:ℚ)

private theorem signed_gap_reflect (s : Slab) (a : ℤ) (g : ℚ) :
    (retained.map (signedGapTerm s a g)).sum = (retained.map (signedGapTerm s (-a) g)).sum := by
  rw [←physical_head_reflection (signedGapTerm s (-a) g)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  have e : -p-(-a)= -(p-a) := by ring
  have negW : radialKernel s (-p) g = radialKernel s p g := by
    simp only [radialKernel,rawKernel,Int.cast_neg,neg_sq]
  simp only [signedGapTerm,neg_inj,negW,e,Int.natAbs_neg]

private theorem signed_gap_abs (s : Slab) (a : ℤ) (g : ℚ) :
    (retained.map (signedGapTerm s a g)).sum = (retained.map (signedGapTerm s (a.natAbs:ℤ) g)).sum := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    exact signed_gap_reflect s a g

theorem occupation_star_le_gap (s : Slab) (a : ℤ) (g : ℚ) :
    occupationStar s.exponent s.minCutoff s.load s.upper g a ≤
      (gap s (occupationPole a).natAbs g:ℝ) := by
  let H := signedHead 15
  let v (q : ℤ) := occupationKernel s.exponent s.load s.upper g (primitiveOddNumber q) /
    |primitiveOddNumber q-primitiveOddNumber a|
  let f := signedGapTerm s (occupationPole a) g
  have hv : v a=0 := by simp [v]
  have he : (∑ q ∈ H.erase a,v q) = ∑ q ∈ H,v q := by
    by_cases ha : a ∈ H
    · have h := sum_erase_add H v ha
      simpa only [hv,add_zero] using h
    · rw [erase_eq_of_notMem ha]
  have hhead : (∑ q ∈ H.erase a,v q) ≤ ((retained.map f).sum:ℝ) := by
    rw [he,←physical_head_sum]
    push_cast
    apply sum_le_sum
    intro q _
    by_cases hq : q=a
    · subst q; simp [v,f,signedGapTerm]
    · have hpa : occupationPole q ≠ occupationPole a := by unfold occupationPole; omega
      have hgap : (((occupationPole q-occupationPole a).natAbs:ℕ):ℝ) =
          |primitiveOddNumber q-primitiveOddNumber a| := by
        rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub]
        simp [occupationPole,primitiveOddNumber]
      dsimp only [f,signedGapTerm,v]
      simp only [if_neg hpa,Rat.cast_div,Rat.cast_natCast,hgap]
      exact div_le_div_of_nonneg_right (occupation_kernel_tick s q g) (abs_nonneg _)
  have ht : 2*33^3*occupationKernel s.exponent s.load s.upper (1-1/(s.minCutoff:ℝ)) 33 ≤ (tail s:ℝ) := by
    have h := radial_le_kernel s (33:ℤ) s.firstLength
    have h' : (rawKernel s 33 s.firstLength:ℝ) ≤ (radialKernel s 33 s.firstLength:ℝ) := by exact_mod_cast h
    rw [occupation_raw_cast] at h'
    dsimp only [tail,Slab.firstLength,firstOmitted] at *
    push_cast at *
    exact mul_le_mul_of_nonneg_left h' (by norm_num)
  have hg := signed_gap_abs s (occupationPole a) g
  change (∑ q ∈ H.erase a,v q)+_/2 ≤ _
  apply (add_le_add hhead (div_le_div_of_nonneg_right ht (by norm_num : 0 ≤ (2:ℝ)))).trans_eq
  dsimp only [f]
  rw [hg]
  rw [gap,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
  exact add_comm ..

#print axioms occupation_star_le_gap
end OpenMathResearch.LongCycleExcedances
