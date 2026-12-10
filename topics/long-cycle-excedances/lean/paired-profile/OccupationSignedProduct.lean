import ActualWindowParts
import OccupationSignedPrimitive

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real CycleProbability
open scoped PowerSeries

private theorem coefficient_of_occupied_product_below {k s : ℕ} (T : Finset ℤ)
    (F : ℤ → ℂ⟦X⟧) (hF : ∀ q t, t < k → PowerSeries.coeff (R := ℂ) t (F q) = 0)
    (hs : s < k*T.card) : PowerSeries.coeff (R := ℂ) s (∏ q ∈ T, F q) = 0 := by
  induction T using Finset.induction_on generalizing s with
  | empty => simp at hs
  | @insert q T hq ih =>
    rw [prod_insert hq, PowerSeries.coeff_mul]
    rw [card_insert_of_notMem hq, Nat.mul_succ] at hs
    apply sum_eq_zero
    intro d hd
    have hsum := mem_antidiagonal.mp hd
    by_cases h : d.1 < k
    · rw [hF q d.1 h, zero_mul]
    · rw [ih (by omega : d.2 < k*T.card), mul_zero]

/-- Below twice the cutoff, the positive-degree occupied coefficient
is precisely the sum of its singleton contributions. -/
theorem occupied_principal_coeff_below_twice {k s : ℕ} (hk : 2 ≤ k) (hs : 0 < s)
    (hdouble : s < 2*k) (θ : ℝ) (A : Finset ℤ) :
    occupiedCoeffAt k s θ A 0 =
      ∑ q ∈ A.erase 0, PowerSeries.coeff (R := ℂ) s (occupiedPrimitive k (cos θ) (sin θ) 0 q) := by
  let F := occupiedPrimitive k (cos θ) (sin θ) 0
  let T := A.erase 0
  have hF (q : ℤ) (t : ℕ) (ht : t < k) : PowerSeries.coeff (R := ℂ) t (F q) = 0 := by
    rw [show F q = occupiedPrimitive k (cos θ) (sin θ) 0 q from rfl, occupiedPrimitive,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, coeff_cutoffCycleNumerator_eq_original hk,
      originalNumeratorCoeff_below ht, Complex.ofReal_zero, mul_zero, mul_zero]
  change PowerSeries.coeff (R := ℂ) s (∏ q ∈ T, (1+F q)) = _
  rw [prod_one_add, map_sum]
  calc
    _ = ∑ U ∈ T.powersetCard 1, PowerSeries.coeff (R := ℂ) s (∏ q ∈ U, F q) := by
      rw [powersetCard_eq_filter, sum_filter]
      apply sum_congr rfl
      intro U _
      by_cases hU : U.card=1
      · simp [hU]
      · rw [if_neg hU]
        by_cases h0 : U.card=0
        · rw [card_eq_zero.mp h0, prod_empty, PowerSeries.coeff_one, if_neg hs.ne']
        · apply coefficient_of_occupied_product_below U F hF
          exact hdouble.trans_le (by
            rw [Nat.mul_comm 2]
            exact Nat.mul_le_mul_left k (by omega))
    _ = _ := by rw [powersetCard_one, sum_map]; simp [F, T]

/-- A signed loss bound for the actual full coefficient at each degree
from the cutoff through the last degree below twice the cutoff. -/
theorem occupied_principal_singleton_loss_le {k j : ℕ} (hk : 2 ≤ k) (hdegree : k ≤ j+1)
    (hdouble : j+1 < 2*k) {θ : ℝ} (hS : 0 < sin θ) (A : Finset ℤ) (cap : ℤ → ℝ)
    (hcap : ∀ q ∈ A.erase 0, centeredPrincipalSignedSine k j θ q ≤ cap q) :
    -((occupiedCoeffAt k (j+1) θ A 0)*pairedPoleDenom (cos θ) (sin θ) 0^(j+1)).re ≤
      ∑ q ∈ A.erase 0, |originalNumeratorCoeff k (j+1)| *
        ‖(pairedPoleDenom (cos θ) (sin θ) q)⁻¹‖^j * cap q / (2 * |(q:ℝ)| * sin θ) := by
  rw [occupied_principal_coeff_below_twice hk (Nat.succ_pos j) hdouble θ A, sum_mul]
  change -((∑ q ∈ A.erase 0, centeredPrincipalPrimitive k j θ q)).re ≤ _
  rw [show ((∑ q ∈ A.erase 0, centeredPrincipalPrimitive k j θ q)).re =
      ∑ q ∈ A.erase 0, (centeredPrincipalPrimitive k j θ q).re from
      map_sum Complex.reAddGroupHom _ _, ← sum_neg_distrib]
  exact sum_le_sum fun q hq => centered_principal_primitive_loss_le hk hdegree hdouble hS
    (ne_of_mem_erase hq) (hcap q hq)

#print axioms occupied_principal_coeff_below_twice
#print axioms occupied_principal_singleton_loss_le
end OpenMathResearch.LongCycleExcedances
