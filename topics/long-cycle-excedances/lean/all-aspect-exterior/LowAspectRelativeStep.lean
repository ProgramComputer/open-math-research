import OriginalIntermediateStep
import LowAspectOriginalBudget

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real LongCycles

theorem low_aspect_relative_step {n k p q : ℕ}
    (hn : 3300 ≤ n) (hk : 1500 ≤ k) (hN : n ≤ 10000) (hl : 2*k ≤ n) (hu : n ≤ 4*k)
    (hp : 0 < p) (hq : 0 < q) (hm : 4*p^2 ≤ n) (hcen : q ≤ ⌊(7/20:ℝ)*sqrt n⌋₊+1) :
    let α (m r : ℕ) := (enumerator m k).coeff r/(r:ℝ)^m
    let δ := (p:ℝ)*(α (n+1) p-α n p);
    -(1/1000:ℝ) < δ/α n q ∧ δ/α n q < 67/100 ∧
      (p ≤ ⌊(7/20:ℝ)*sqrt n⌋₊ → q ≤ ⌊(7/20:ℝ)*sqrt n⌋₊ → δ/α n q < 57/100) := by
  obtain ⟨ha,tiny,near,center⟩ := original_low_aspect_increment_budgets hn hN hl hu hm hq hcen
  obtain ⟨lo,hi⟩ := original_intermediate_normalized_step_two_cycles hN hk hl hp hm
  refine ⟨(lt_div_iff₀ ha).mpr ?_,(div_lt_iff₀ ha).mpr (hi.trans_lt near),?_⟩
  · rw [neg_mul]
    exact (neg_lt_neg tiny).trans_le lo
  · intro a b
    exact (div_lt_iff₀ ha).mpr (hi.trans_lt (center a b))

#print axioms low_aspect_relative_step
end RepositoryQuotientAudit
