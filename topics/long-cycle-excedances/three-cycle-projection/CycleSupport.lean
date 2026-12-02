import NeighborConvolution

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset

/-- Reindex a zero-extended convolution by its admissible companion lengths.
The range length becomes zero automatically below the sum of the cutoffs. -/
theorem cycle_conv_reindex {a b : ℕ} {F G : ℕ → ℝ} (hF : ∀ i<a, F i=0)
    (hG : ∀ i<b, G i=0) (n : ℕ) :
    cycleConv F G n = ∑ j ∈ range (n+1-a-b), F (a+j)*G (n-(a+j)) := by
  let S := (range (n+1)).filter (fun i => a ≤ i ∧ b ≤ n-i)
  have hsum : cycleConv F G n = ∑ i ∈ S, F i*G (n-i) := by
    unfold cycleConv
    symm
    apply sum_subset (filter_subset ..)
    intro i hir hi
    by_cases h : i<a
    · rw [hF i h,zero_mul]
    · have hg : n-i<b := by
        by_contra! hh
        exact hi (mem_filter.mpr ⟨hir,by omega,hh⟩)
      rw [hG _ hg,mul_zero]
  rw [hsum]
  apply sum_bij' (fun i _ => i-a) (fun j _ => a+j)
  · intro i hi
    obtain ⟨hn,ha,hb⟩ := mem_filter.mp hi
    have := mem_range.mp hn
    exact mem_range.mpr (by omega)
  · intro j hj
    have := mem_range.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega⟩
  · intro i hi
    have := (mem_filter.mp hi).2.1
    omega
  · intro j _
    omega
  · intro i hi
    have := (mem_filter.mp hi).2.1
    rw [show a+(i-a)=i by omega]

theorem cycle_conv_before_start {a b : ℕ} {F G : ℕ → ℝ} (hF : ∀ i<a, F i=0)
    (hG : ∀ i<b, G i=0) {n : ℕ} (hn : n<a+b) : cycleConv F G n=0 := by
  rw [cycle_conv_reindex hF hG,show n+1-a-b=0 by omega,sum_range_zero]

#print axioms cycle_conv_reindex
#print axioms cycle_conv_before_start
end OpenMathResearch.LongCycleExcedances
