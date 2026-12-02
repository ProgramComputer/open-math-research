import TiltedNumeratorMass

set_option autoImplicit false
noncomputable section

namespace OpenMathResearch.LongCycleExcedances
open CycleProbability Finset Real

private theorem unweighted_block_mass {k : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 2 ≤ k) (b : ℕ) :
    (∑ i ∈ range k, (k:ℝ)*|numeratorDiff k d (b*k+i+1)|) ≤ 1/(b.factorial:ℝ) := by
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  by_cases hz : b = 0
  · subst b
    simp only [Nat.zero_mul,Nat.zero_add,Nat.factorial_zero,Nat.cast_one,div_one]
    rw [sum_eq_single_of_mem (k-1) (mem_range.mpr (by omega))]
    · have he : k-1+1=k := by omega
      rw [he,hd.numeratorDiff_at_cutoff (by omega),abs_of_pos (by positivity)]
      simp [hk₀.ne']
    · intro i hi hne
      have hlt : i+1 < k := by have := mem_range.mp hi; omega
      simp [numeratorDiff_below d hlt]
  · apply (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
      (numerator_block_atom_size hd hk (h:=b) (by omega) (mem_range.mp hi)) hk₀.le)).trans_eq
    simp only [sum_const,card_range,nsmul_eq_mul]
    field_simp

/-- Absolute unweighted numerator mass for the high-angle occupied products.
The isolated cutoff atom is counted once, and the remaining block masses
are bounded by the exponential series with argument one. -/
theorem high_angle_numerator_mass {k : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 2 ≤ k) (N : ℕ) :
    (∑ s ∈ Icc k N, (k:ℝ)*|numeratorDiff k d s|) < 11/4 := by
  let f (s : ℕ) := (k:ℝ)*|numeratorDiff k d s|
  have hf (s:ℕ) : 0 ≤ f s := by dsimp [f]; positivity
  have hwalk (H : ℕ) : (∑ s ∈ range (H*k), f (s+1)) ≤ ∑ b ∈ range H, 1/(b.factorial:ℝ) := by
    induction H with
    | zero => simp
    | succ H ih =>
      rw [Nat.succ_mul,sum_range_add,sum_range_succ]
      exact add_le_add ih (unweighted_block_mass hd hk H)
  have hs : Icc k N ⊆ range ((N+1)*k+1) := by
    intro s h
    apply mem_range.mpr
    have := (mem_Icc.mp h).2
    nlinarith
  have hsum := sum_le_sum_of_subset_of_nonneg (f:=f) hs (fun s _ _ => hf s)
  rw [sum_range_succ' f] at hsum
  have hz : f 0=0 := by simp [f,numeratorDiff_below d (by omega : 0 < k)]
  rw [hz,add_zero] at hsum
  apply (hsum.trans (hwalk (N+1))).trans_lt
  have expSum := NormedSpace.expSeries_div_hasSum_exp (1:ℝ)
  have hu := expSum.summable.sum_le_tsum (range (N+1)) (fun b _ => by positivity)
  rw [expSum.tsum_eq,Real.exp_eq_exp_ℝ.symm] at hu
  simp only [one_pow] at hu
  exact hu.trans_lt (Real.exp_one_lt_d9.trans (by norm_num))

#print axioms high_angle_numerator_mass
end OpenMathResearch.LongCycleExcedances
