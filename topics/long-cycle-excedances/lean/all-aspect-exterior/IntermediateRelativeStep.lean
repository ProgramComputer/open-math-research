import OriginalIntermediateStep
import IntermediateGridScalar

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles Real

/-- Compare the change at one rank against the original coefficient at any
central rank. The ranks need not coincide. -/
theorem intermediate_relative_step {n k p q : ℕ} (hn : 1000 ≤ n) (hN : n < 10000)
    (hc : 4*k ≤ n) (hK : n ≤ 20*k) (hp : 0 < p) (hq : 0 < q) (hmesh : 4*p^2 ≤ n)
    (hcentral : q ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊+1) :
    let α (m r : ℕ) := (enumerator m k).coeff r/(r:ℝ)^m
    let δ := (p:ℝ)*(α (n+1) p-α n p);
    -(1/1000:ℝ) < δ/(α n q) ∧ δ/(α n q) < 46/100 := by
  have ⟨pos,upper,tiny⟩ := original_intermediate_grid_scalar hn hN hc hK hp hq hmesh hcentral
  have ⟨lo,hi⟩ := original_intermediate_normalized_step hn hN.le (by omega) hc hp hmesh
  constructor
  · apply (lt_div_iff₀ pos).mpr
    rw [neg_mul]
    exact (neg_lt_neg tiny).trans_le lo
  · exact (div_lt_iff₀ pos).mpr (hi.trans_lt upper)

#print axioms intermediate_relative_step
end RepositoryQuotientAudit
