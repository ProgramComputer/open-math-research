import ActualPrincipalPair
import PrincipalBudgetJoin
import OccupationSignedProduct

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real CycleProbability
open scoped PowerSeries

private theorem original_cutoff_weight_nonneg (k r : ℕ) :
    0 ≤ cutoffWeight k (originalProbability k) r := by
  classical
  unfold cutoffWeight
  split
  · unfold originalProbability
    apply div_nonneg _ (by positivity)
    unfold LongCycles.enumerator
    rw [Polynomial.eval_finsetSum]
    apply sum_nonneg
    intro σ _
    split <;> simp
  · exact le_rfl

private theorem occupied_principal_constant {k : ℕ} (hk : 2 ≤ k)
    (θ : ℝ) (A : Finset ℤ) : occupiedCoeffAt k 0 θ A 0 = 1 := by
  unfold occupiedCoeffAt
  rw [PowerSeries.coeff_zero_eq_constantCoeff,map_prod]
  apply prod_eq_one
  intro q _
  rw [map_add,map_one,← PowerSeries.coeff_zero_eq_constantCoeff,occupiedPrimitive,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_rescale,coeff_cutoffCycleNumerator_eq_original hk,
    originalNumeratorCoeff_below (by omega : 0<k),Complex.ofReal_zero]
  simp

/-- The literal cutoff weight is nonnegative. A signed upper bound for
each centered coefficient can therefore be used in the old row deficit. -/
theorem signed_principal_row_deficit {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (θ : ℝ) (A : Finset ℤ) (cap : ℕ → ℝ)
    (hcap : ∀ t ∈ range (n+1), 0<t →
      -((occupiedCoeffAt k t θ A 0)*pairedPoleDenom (cos θ) (sin θ) 0^t).re ≤ cap t) :
    let d := originalProbability k
    (k:ℝ)*d n-(k:ℝ)*(principalCenteredRow k n d θ A).re ≤
      ∑ t ∈ range (n+1), if 0<t then (k:ℝ)*cutoffWeight k d (n-t)*cap t else 0 := by
  let d := originalProbability k
  let w := pairedPoleDenom (cos θ) (sin θ) 0
  let f (t : ℕ) := (cutoffWeight k d (n-t):ℂ)*(occupiedCoeffAt k t θ A 0*w^t)
  have hz : f 0=(d n:ℂ) := by
    simp [f,occupied_principal_constant hk,cutoffWeight,hn]
  have ht (t : ℕ) (h : t ∈ range n) :
      -(k:ℝ)*(f (t+1)).re ≤ (k:ℝ)*cutoffWeight k d (n-(t+1))*cap (t+1) := by
    have hmem : t+1 ∈ range (n+1) := mem_range.mpr (by have := mem_range.mp h; omega)
    calc
      _ = ((k:ℝ)*cutoffWeight k d (n-(t+1))) * (-(occupiedCoeffAt k (t+1) θ A 0*w^(t+1)).re) := by
        simp [f,Complex.mul_re]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcap _ hmem (Nat.succ_pos t))
        (mul_nonneg (Nat.cast_nonneg k) (original_cutoff_weight_nonneg ..))
  have hsum := sum_le_sum ht
  rw [← mul_sum] at hsum
  change _ - (k:ℝ)*(∑ t ∈ range (n+1), f t).re ≤ _
  rw [sum_range_succ',sum_range_succ',hz,Complex.add_re,Complex.ofReal_re]
  have hre : (∑ t ∈ range n, f (t+1)).re=∑ t ∈ range n,(f (t+1)).re :=
    map_sum Complex.reAddGroupHom (fun t => f (t+1)) (range n)
  simp only [hre,lt_self_iff_false,if_false,add_zero,Nat.zero_lt_succ,if_true]
  linarith only [hsum]

/-- Below twice the cutoff the old-row principal deficit uses each
signed singleton. The remaining degrees use the usual occupied norm. -/
theorem signed_principal_row_deficit_with_singletons {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    {θ : ℝ} (hS : 0 < sin θ) (A : Finset ℤ) (cap : ℕ → ℤ → ℝ)
    (hcap : ∀ j, k ≤ j+1 → j+1 < 2*k → ∀ q ∈ A.erase 0,
      centeredPrincipalSignedSine k j θ q ≤ cap (j+1) q) :
    let d := originalProbability k
    (k:ℝ)*d n-(k:ℝ)*(principalCenteredRow k n d θ A).re ≤
      ∑ t ∈ range (n+1), if 0<t then (k:ℝ)*cutoffWeight k d (n-t)*
        (if k≤t ∧ t<2*k then ∑ q ∈ A.erase 0, |originalNumeratorCoeff k t| *
          ‖(pairedPoleDenom (cos θ) (sin θ) q)⁻¹‖^(t-1) * cap t q /(2 * |(q:ℝ)| * sin θ)
        else ‖occupiedCoeffAt k t θ A 0‖) else 0 := by
  apply signed_principal_row_deficit hk hn θ A
  intro t _ ht
  by_cases H : k≤t ∧ t<2*k
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [if_pos H, show j+1-1=j by omega]
    exact occupied_principal_singleton_loss_le hk H.1 H.2 hS A (cap (j+1)) (hcap j H.1 H.2)
  · rw [if_neg H]
    apply le_trans (neg_le_abs _)
    apply (Complex.abs_re_le_norm _).trans_eq
    rw [norm_mul,norm_pow,principal_angular_unit,one_pow,mul_one]

#print axioms signed_principal_row_deficit
#print axioms signed_principal_row_deficit_with_singletons
end OpenMathResearch.LongCycleExcedances
