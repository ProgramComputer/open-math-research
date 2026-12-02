import IntermediatePrincipal
import RepositoryCoarseDeterminant

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real Finset Filter OpenMathResearch.LongCycleExcedances CycleProbability
open scoped Topology

/-- On each of the nine certified aspect intervals, the upper endpoint times
the cutoff pays for the angular estimates. The physical degrees in both rows
and all four error terms continue to be the original degrees. -/
theorem intermediate_original_determinant (slab : Fin 9) {j n : ℕ}
    (hsize : 10000 ≤ linearSlabX slab*(j+2)) (hlo : cutoffSlabLower slab*(j+2) ≤ n)
    (hhi : n ≤ linearSlabX slab*(j+2)) {θ : ℝ} (hS : 0 < sin θ)
    (hC : 0 ≤ cos θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2) :
    93581/10^6 < scaledOriginalDeterminant (j+2) n θ := by
  let q := coarseOriginalLedger slab
  have hq := coarseOriginalLedger_zero slab
  have hrec := coarseOriginalLedger_recurrence slab
  let lower := cutoffSlabLower slab
  let d := originalProbability (j+2)
  have hd : Spec (j+2) d := originalProbability_spec (by omega)
  have hl : 0 < lower := by dsimp only [lower]; fin_cases slab <;> norm_num [cutoffSlabLower]
  have hkn : j+2 ≤ n :=
    (show j+2 ≤ lower*(j+2) by simpa using Nat.mul_le_mul_right (j+2) hl).trans hlo
  have hlim : originalScaledPrincipal j θ - fourErrorHead slab q ≤
      scaledOriginalDeterminant (j+2) n θ := by
    apply determinant_of_window_errors hS (original_angular_window_limit (by omega) hS hC)
    apply Eventually.of_forall
    intro M
    let A := symmetricPoleWindow M
    have he := finite_determinant_against_row hd (by omega) hkn M hS
    have hp := principal_row_discrepancy M j n d hS
    have h₁ := intermediate_principal_head slab hsize hhi hlo hS hU A q hq hrec
    have h₂ := nonprincipal_slab_head_of_spec_of_slab_size slab hd hsize hhi hl hlo hS hU A q hq hrec
    have h₃ := regular_slab_head_of_spec_of_slab_size slab hd hsize hhi hl hlo hS hU A q hq hrec
    have h₄ := cutoff_jump_head_of_spec_of_virtual_size slab hd hsize hlo hhi hS hU A q hq hrec
    change doubledPrincipalError j n d A θ < principalHeadEstimate lower q at h₁
    dsimp only [A,lower] at h₁ h₂ h₃ h₄
    dsimp only at he ⊢
    unfold fourErrorHead
    linarith only [he,hp,h₁,h₂,h₃,h₄]
  have principal := intermediate_principal_lower slab hsize hhi hS hU
  have budget := coarse_four_budget slab
  change fourErrorHead slab q + 93581/10^6 ≤ _ at budget
  linarith only [hlim,principal,budget]

#check intermediate_original_determinant
#print axioms intermediate_original_determinant
end RepositoryQuotientAudit
