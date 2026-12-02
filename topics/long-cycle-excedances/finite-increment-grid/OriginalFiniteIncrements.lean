import GridColorIncrement
import GridLaterBudgets

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles Real OpenMathResearch.FiniteIncrement

/-- All near-rank changes at the original lower and successor sizes, with the
sharper upper bound at central ranks. The threshold may be as low as two. -/
theorem original_finite_relative_step {n k p q : ℕ}
    (lo : 251 ≤ n) (hi : n ≤ 999) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hp : 0 < p) (hq : 0 < q) (mesh : 4*p^2 ≤ n)
    (hQ : q ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊+1) :
    let α (m r : ℕ) := (enumerator m k).coeff r / (r:ℝ)^m
    let δ := (p:ℝ)*(α (n+1) p - α n p);
    -(1/1000:ℝ) < δ/α n q ∧ δ/α n q < 67/100 ∧
      (p ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊ → q ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊ → δ/α n q < 57/100) := by
  let δ := (p:ℝ)*(gridAlpha (n+1) k p - gridAlpha n k p)
  have h := physical_finite_increment_budgets (d:=k-1) lo hi hp hq mesh (by omega)
    ((rankCenter_eq_floor n).symm ▸ hQ)
  have D : denominatorFloor n q ≤ gridAlpha n k q := by
    simpa only [denominatorFloor,transformLoss,mul_assoc] using grid_alpha_lower hk hkn hq
  have pos := h.1.trans_le D
  obtain ⟨sl,su⟩ := grid_alpha_step hk hkn hp
  have low : -((p:ℝ)*transformLoss (n+1) p) ≤ δ := by
    simpa only [δ,transformLoss,Nat.cast_add_one,mul_assoc,mul_comm,mul_left_comm] using sl
  have up : δ ≤ physicalGrid p n (k-1)+(p:ℝ)*transformLoss n p := by
    simpa only [δ,transformLoss,mul_assoc,mul_comm,mul_left_comm] using su
  change -(1/1000:ℝ) < δ/gridAlpha n k q ∧ δ/gridAlpha n k q < 67/100 ∧ _
  refine ⟨(lt_div_iff₀ pos).mpr ?_,(div_lt_iff₀ pos).mpr ?_,?_⟩
  · rw [neg_mul]
    apply (neg_lt_neg _).trans_le low
    exact h.2.1.trans_le (mul_le_mul_of_nonneg_left D (by norm_num))
  · exact (up.trans_lt h.2.2.1).trans_le (mul_le_mul_of_nonneg_left D (by norm_num))
  · intro pC qC
    apply (div_lt_iff₀ pos).mpr
    exact (up.trans_lt (h.2.2.2 ((rankCenter_eq_floor n).symm ▸ pC)
      ((rankCenter_eq_floor n).symm ▸ qC))).trans_le (mul_le_mul_of_nonneg_left D (by norm_num))

#check @original_finite_relative_step
#print axioms original_finite_relative_step
end RepositoryQuotientAudit
