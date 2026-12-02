import CoveredRanges
import GridNormalization
import GridBudgetTransfer
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Real.Sqrt

namespace OpenMathResearch.FiniteIncrement

theorem rankCenter_eq_floor (n : ℕ) : rankCenter n = ⌊(7/20:ℝ)*Real.sqrt n⌋₊ := by
  unfold rankCenter
  rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt, ← Nat.floor_div_natCast]
  congr 1
  push_cast
  rw [Real.sqrt_mul (by norm_num)]
  norm_num
  ring

private theorem later_budget (b : Block) {n p q Q cap d : ℕ}
    (ok : checksBlock b = true) (hb : checksBudget b Q cap = true)
    (rank : b.rank = p) (start : b.first ≤ n) (hN : p ≤ b.first) (hQ : Q ≤ b.first)
    (hp : 0 < p) (hq : 0 < q) (hqQ : q ≤ Q) (hd : d ≤ n) :
    0 < denominatorFloor n q ∧
    physicalGrid p n d + p*transformLoss n p < ((cap:ℝ)/100)*denominatorFloor n q ∧
    p*transformLoss (n+1) p < (1/1000:ℝ)*denominatorFloor n q := by
  subst p
  obtain ⟨pos,near,low⟩ := budget_to_real b hb hp (by omega)
  have den := denominatorFloor_mono hq hqQ hQ start
  have grid : physicalGrid b.rank n d ≤ (b.peak:ℝ)/(b.rank:ℝ)^b.first := by
    apply physicalGrid_later_le hp start _ d hd
    intro e he
    rw [physicalGrid_eq_integer hp he]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (checked_peak b ok he)) (by positivity)
  have w : 0 ≤ (b.rank:ℝ) := Nat.cast_nonneg _
  have old := mul_le_mul_of_nonneg_left (transformLoss_size hp hN start) w
  have next := mul_le_mul_of_nonneg_left (transformLoss_size (N:=b.first+1) (n:=n+1)
    hp (by omega) (by omega)) w
  exact ⟨pos.trans_le den,((add_le_add grid old).trans_lt near).trans_le
    (mul_le_mul_of_nonneg_left den (by positivity)),
    (next.trans_lt low).trans_le (mul_le_mul_of_nonneg_left den (by norm_num))⟩

/-- Finite arithmetic at the endpoints controls every size and every numerator degree. -/
theorem physical_finite_increment_budgets {n p q d : ℕ} (lo : 251 ≤ n) (hi : n ≤ 999)
    (hp : 0 < p) (hq : 0 < q) (mesh : 4*p^2 ≤ n) (hd : d ≤ n) (hqH : q ≤ rankCenter n+1) :
    0 < denominatorFloor n q ∧
    p*transformLoss (n+1) p < (1/1000:ℝ)*denominatorFloor n q ∧
    physicalGrid p n d + p*transformLoss n p < (67/100:ℝ)*denominatorFloor n q ∧
    (p ≤ rankCenter n → q ≤ rankCenter n →
      physicalGrid p n d + p*transformLoss n p < (57/100:ℝ)*denominatorFloor n q) := by
  obtain ⟨b,ok,start,_,rank,center,rsmall,qsmall⟩ := checked_block_exists lo hi hp mesh
  have h := later_budget b ok (checked_near b ok) rank start (rank ▸ rsmall) qsmall
    hp hq (center ▸ hqH) hd
  refine ⟨h.1,h.2.2,h.2.1,?_⟩
  intro pC qC
  exact (later_budget b ok (checked_center b ok (by omega)) rank start (rank ▸ rsmall)
    (by omega) hp hq (by omega) hd).2.1

#print axioms physical_finite_increment_budgets
end OpenMathResearch.FiniteIncrement
