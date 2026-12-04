import OccupationSlabOmitted
import OccupationHeadInsertion
import OccupationHeadCenter
import OccupationDeterminant

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability OccupationCertificate

/-- The arithmetic head is paired in absolute odd-pole coordinates. The
omitted part is charged to the weighted tail before reflection. -/
theorem occupation_join_component {s : Slab} {k n : ℕ} {θ : ℝ}
    (h : OccupationInstance s k n θ) (c : SlabCertificate s) (P : Finset ℤ) (f : ℤ → ℝ)
    (pick : Costs ℚ → ℝ) (hadd : ∀ A B, pick (A.add B)=pick A+pick B)
    (hpos : ∀ p ∈ centers, 0 ≤ pick (headCosts s p c.q[p/2]!))
    (hhead : ∀ a ∈ P, a ∈ signedHead 15 → 2*f a ≤
      pick (headCosts s (occupationPole a).natAbs c.q[(occupationPole a).natAbs/2]!))
    (B : ℝ) (hB : 0 ≤ B) (homit : ∀ a ∈ P, a ∉ signedHead 15 → f a ≤ occupationOuterWeight s a*B)
    (ht : (tail s:ℝ)*B=pick (tailCosts s)) : (∑ a ∈ P,f a) ≤ pick (costs s c.q) := by
  let H := signedHead 15
  let T := P.filter (fun a => a ∉ H)
  let v (p : ℕ) := pick (headCosts s p c.q[p/2]!)
  have htail : (∑ a ∈ T,2*f a) ≤ 2*pick (tailCosts s) := by
    rw [←mul_sum,←ht]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : 0 ≤ (2:ℝ))
    have hw := h.omitted_weight T (fun _ ha => (mem_filter.mp ha).2)
    apply (sum_le_sum (g:=fun a => occupationOuterWeight s a*B) (fun a ha =>
      homit a (mem_filter.mp ha).1 (mem_filter.mp ha).2)).trans
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right hw hB
  have hj := occupation_split_sum H P (fun a => 2*f a) (fun a => v (occupationPole a).natAbs)
    (fun a ha => hpos _ (physical_centers a ha)) hhead htail
  rw [←mul_sum,occupation_center_pair_sum] at hj
  rw [occupation_total_component _ _ pick hadd]
  linarith only [hj]

/-- Each of the five arithmetic entries is nonnegative, including at a
retained center absent from the finite physical window. -/
theorem occupation_head_pos {s : Slab} (hs : 0 < s.angle) (p : ℕ) (q : Array ℕ) :
    let H := headCosts s p q
    0 ≤ (H.principal:ℝ) ∧ 0 ≤ (H.farValue:ℝ) ∧ 0 ≤ (H.regularJump:ℝ) ∧
      0 ≤ (H.markedCutoff:ℝ)+(H.cutoffAtoms:ℝ) := by
  have h₁ := occupation_head_component s p q (fun x => (x.principal:ℝ)) (fun _ _ => Rat.cast_add ..)
  have h₂ := occupation_head_component s p q (fun x => (x.farValue:ℝ)) (fun _ _ => Rat.cast_add ..)
  have h₃ := occupation_head_component s p q (fun x => (x.regularJump:ℝ)) (fun _ _ => Rat.cast_add ..)
  have h₄ := occupation_head_component s p q (fun x => (x.markedCutoff:ℝ)) (fun _ _ => Rat.cast_add ..)
  have h₅ := occupation_head_component s p q (fun x => (x.cutoffAtoms:ℝ)) (fun _ _ => Rat.cast_add ..)
  dsimp only at h₁ h₂ h₃ h₄ h₅ ⊢
  rw [h₁,h₂,h₃,h₄,h₅]
  simp only [Rat.cast_zero,zero_add]
  have hp := occupation_bin_nonnegative s hs p
  refine ⟨sum_nonneg (fun b _ => by exact_mod_cast (hp b q).1),
    sum_nonneg (fun b _ => by exact_mod_cast (hp b q).2.1),
    sum_nonneg (fun b _ => by exact_mod_cast (hp b q).2.2.1),?_⟩
  have hm : 0 ≤ ∑ b ∈ range (s.last+1),((binCosts s p b q).markedCutoff:ℝ) :=
    sum_nonneg (fun b _ => by exact_mod_cast (hp b q).2.2.2)
  have ha : 0 ≤ 2*radialKernel s p 1*atomCost s (gap s p s.firstLength) :=
    mul_nonneg (mul_nonneg (by norm_num) (occupation_rounded_nonneg ..)) (occupation_atom_cost_nonneg ..)
  simp only [binCosts,Rat.cast_zero,sum_const_zero,add_zero]
  exact add_nonneg hm (by exact_mod_cast ha)

#print axioms occupation_join_component
end OpenMathResearch.LongCycleExcedances
