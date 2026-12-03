import OriginalLongCycleExcedance

set_option autoImplicit false
noncomputable section
namespace AuditLongCycleAll
open Polynomial Finset Function

/-- Independently state the two sums and the complete alternating factorizations. -/
def polynomial (k m : ℕ) : ℝ[X] := by
  classical
  exact ∑ f ∈ (univ : Finset (Equiv.Perm (Fin m))).filter
    (fun f => ∀ i, k ≤ minimalPeriod (f : Fin m → Fin m) i),
    X ^ ((univ : Finset (Fin m)).filter fun i => i.val < (f i).val).card

def claim : Prop :=
  ∀ k n : ℕ, 3 ≤ k → k ≤ n →
  ∃ (x : Fin (n-2) → ℝ) (y : Fin (n-2+1) → ℝ) (u v : ℝ),
    u ≠ 0 ∧ v ≠ 0 ∧
    polynomial k n = X * (C u * ∏ i, (X - C (x i))) ∧
    polynomial k (n+1) = X * (C v * ∏ i, (X - C (y i))) ∧
    StrictMono x ∧ StrictMono y ∧
    (∀ i, x i < 0) ∧ (∀ j, y j < 0) ∧
    ∀ i, y i.castSucc < x i ∧ x i < y i.succ

theorem comparison : RepositoryQuotientAudit.OriginalLongCycleExcedanceConjecture = claim := rfl

theorem original : claim :=
  RepositoryQuotientAudit.original_long_cycle_excedance_conjecture

#print axioms comparison
#print axioms original
#print claim
#print polynomial
end AuditLongCycleAll
