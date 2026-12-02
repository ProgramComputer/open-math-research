import OccupationHead
import OccupationCutoffLoss
import ActualWindowError
import RepositoryFourErrorDeterminant

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real CycleProbability

/-- Only finitely many retained centers need individual budgets; the other
centers can share a single tail bound. The finite pole window may omit
retained poles. -/
theorem occupation_split_sum (H P : Finset ℤ) (f v : ℤ → ℝ) {B : ℝ}
    (hpos : ∀ a ∈ H, 0 ≤ v a) (hhead : ∀ a ∈ P, a ∈ H → f a ≤ v a)
    (htail : (∑ a ∈ P.filter (fun a => a ∉ H), f a) ≤ B) :
    (∑ a ∈ P,f a) ≤ (∑ a ∈ H,v a)+B := by
  rw [←sum_filter_add_sum_filter_not P (fun a => a ∈ H) f]
  apply add_le_add _ htail
  apply (sum_le_sum (g:=v) (fun a ha => hhead a (mem_filter.mp ha).1 (mem_filter.mp ha).2)).trans
  exact sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.mp ha).2) (fun a ha _ => hpos a ha)

/-- Centerwise costs sum to a lower bound for the actual determinant.
The signed degree-zero contribution is kept at both principal poles. -/
theorem occupation_window_determinant {n k M : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) {θ : ℝ} (hS : 0 < sin θ)
    {principal far regular marked atoms : ℝ}
    (hprincipal : let P := symmetricPoleWindow M
      2*((k:ℝ)*originalProbability k n-(k:ℝ)*(principalCenteredRow k n (originalProbability k) θ P).re)
        ≤ principal)
    (hfar : let P := symmetricPoleWindow M
      (∑ a ∈ (P.erase 0).erase (-1), occupationOldCost k n θ P a) ≤ far)
    (hreg : let P := symmetricPoleWindow M
      (∑ a ∈ P, occupationJumpCost k n θ P a) ≤ regular)
    (hins : let P := symmetricPoleWindow M
      (∑ a ∈ P, occupationInsertion k n θ a (P.erase a)) ≤ marked+atoms) :
    2*(k:ℝ)*originalProbability k n-(principal+far+regular+marked+atoms) ≤
      ((k:ℝ)/sin θ)*(windowDeterminant k n θ (symmetricPoleWindow M)).re := by
  let P := symmetricPoleWindow M
  let d := originalProbability k
  have h := finite_determinant_against_row (originalProbability_spec hk) hk hn M hS
  have h₁ : finiteNonprincipalValueCost k n d θ P ≤ far := hfar
  have h₂ : finiteRegularCost k n d θ P ≤ regular := hreg
  have h₃ : finiteCutoffJump k n d θ P ≤ marked+atoms := hins
  dsimp only at h hprincipal
  change 2*(k:ℝ)*(principalCenteredRow k n d θ P).re-
    ((k:ℝ)/sin θ)*(windowDeterminant k n θ P).re ≤ _ at h
  change 2*((k:ℝ)*d n-(k:ℝ)*(principalCenteredRow k n d θ P).re) ≤ principal at hprincipal
  change 2*(k:ℝ)*d n-_ ≤ ((k:ℝ)/sin θ)*(windowDeterminant k n θ P).re
  linarith only [h,h₁,h₂,h₃,hprincipal]

end OpenMathResearch.LongCycleExcedances

namespace RepositoryQuotientAudit
open Filter Real OpenMathResearch.LongCycleExcedances CycleProbability

theorem occupation_determinant_positive {k n : ℕ} (hk : 2 ≤ k) {θ : ℝ} (hS : 0 < sin θ)
    (hC : 0 ≤ cos θ) {B : ℝ} (hpos : 0 < B)
    (hbound : ∀ M, B ≤ ((k:ℝ)/sin θ)*(windowDeterminant k n θ (symmetricPoleWindow M)).re) :
    0 < scaledOriginalDeterminant k n θ :=
  hpos.trans_le (ge_of_tendsto' (original_angular_window_limit hk hS hC) hbound)

#print axioms OpenMathResearch.LongCycleExcedances.occupation_window_determinant
#print axioms occupation_determinant_positive
end RepositoryQuotientAudit
