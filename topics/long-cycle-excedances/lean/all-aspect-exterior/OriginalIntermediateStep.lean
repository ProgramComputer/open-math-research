import OriginalIntermediateGridPeak
import IntermediateTransformError

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles OpenMathResearch.LongCycleExcedances
open OpenMathResearch.LongCycleExcedances.ColorAnchor

/-- Bound the change of the literal normalized strict-excedance coefficient,
including its sign asymmetry, when the new maximum is inserted. -/
theorem original_intermediate_normalized_step {n k p : ℕ} (hn : 1000 ≤ n) (hN : n ≤ 10000)
    (hk : 50 ≤ k) (hc : 4*k ≤ n) (hp : 0 < p) (hr : 4*p^2 ≤ n) :
    let α := fun m : ℕ => (enumerator m k).coeff p/(p:ℝ)^m
    -(1/1000000:ℝ) ≤ (p:ℝ)*(α (n+1)-α n) ∧
      (p:ℝ)*(α (n+1)-α n) ≤ (p:ℝ)/((n:ℝ)+1)+(47/100)/√(k:ℝ)+1/1000000 := by
  let F := fun m : ℕ => realCount m p k/(p:ℝ)^m
  let E := fun m : ℕ => (enumerator m k).coeff p/(p:ℝ)^m
  have cap : p ≤ 50 := by
    by_contra! h
    have large : 51 ≤ p := by omega
    nlinarith only [hN,hr,Nat.mul_le_mul large large]
  have scale : 50*p ≤ n := by
    by_cases h : 13 ≤ p
    · nlinarith only [hr,Nat.mul_le_mul_right p h]
    · omega
  have err (m : ℕ) (hm : n ≤ m) (hM : m ≤ n+1) :
      0 ≤ (p:ℝ)*(F m-E m) ∧ (p:ℝ)*(F m-E m) ≤ 1/1000000 := by
    have he := original_color_acceptance_error (show 0 < m by omega) hp (show 2 ≤ k by omega)
    rw [sub_div] at he
    change 0 ≤ F m-E m ∧ F m-E m ≤ _ at he
    exact ⟨mul_nonneg (by positivity) he.1,
      (mul_le_mul_of_nonneg_left he.2 (by positivity : (0:ℝ) ≤ p)).trans
        (intermediate_transform_error (by omega) hp cap (scale.trans hm))⟩
  have lo := err n le_rfl (by omega)
  have hi := err (n+1) (by omega) le_rfl
  have counted := intermediate_acceptance_step hk hc hp
  change 0 ≤ (p:ℝ)*(F (n+1)-F n) ∧ (p:ℝ)*(F (n+1)-F n) ≤ _ at counted
  change -(1/1000000:ℝ) ≤ (p:ℝ)*(E (n+1)-E n) ∧ (p:ℝ)*(E (n+1)-E n) ≤ _
  exact ⟨by linarith only [hi.2,lo.1,counted.1], by linarith only [lo.2,hi.1,counted.2]⟩

#print axioms original_intermediate_normalized_step
end RepositoryQuotientAudit
