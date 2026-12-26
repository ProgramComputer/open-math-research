import SplitDegree

noncomputable section
namespace CellAverage
open Finset

variable {n m : ℕ} {f : ℝ → ℝ → Poly} {x y a : ℕ → ℝ}

/-- With a combined degree bound of 2n-1, each monomial has degree
less than n on at least one of its two sides. -/
theorem Joint.vanish_sum (h : Joint (2*n-1) f) (hn : 0 < n)
    (ha : ∀ z ∈ basis (n-1), ∑ i ∈ range m, a i * (x i ^ z.1 * y i ^ z.2) = 0)
    (w : Table) (hw : ∀ i j, i+j < n → w i j = 0) :
    ∑ i ∈ range m, a i * f (x i) (y i) w = 0 := by
  induction h with
  | zero => simp
  | term c d i j b =>
    by_cases e : i+j < n
    · simp only [hw i j e,mul_zero,sum_const_zero]
    have eq := ha ⟨c,d⟩ ((mem_basis _ _).mpr (by dsimp; omega))
    simp only [← mul_assoc,← sum_mul]
    simp only [← mul_assoc] at eq
    exact mul_eq_zero_of_left eq _
  | plus _ _ r s => simp only [mul_add,sum_add_distrib,r,s,add_zero]
  | times c _ r => simp only [mul_left_comm _ c,← mul_sum,r,mul_zero]

theorem Joint.vanish_all (h : Joint (2*n-1) f) (hn : 0 < n)
    (degree : ∀ s r, Degree (2*n) (f s r))
    (ha : ∀ z ∈ basis (n-1), ∑ i ∈ range m, a i * (x i ^ z.1 * y i ^ z.2) = 0)
    (hb : ∀ z ∈ basis (n-1), ∑ i ∈ range m, a i * coeff (f (x i) (y i)) z.1 z.2 = 0)
    (w : Table) : ∑ i ∈ range m, a i * f (x i) (y i) w = 0 := by
  let v : Table := fun i j => if i+j < n then 0 else w i j
  have e := h.vanish_sum hn ha v (by intro i j r; exact ite_eq_left r)
  rw [← e]
  have d : ∀ i ∈ range m, Degree (2*n) (f (x i) (y i)) := fun i _ => degree _ _
  rw [row_expansion d, row_expansion d a v]
  refine sum_congr rfl ?_
  intro z _
  dsimp only [v]
  split
  · rename_i h
    rw [hb z ((mem_basis _ _).mpr (by omega)), zero_mul, zero_mul]
  · rfl

end CellAverage
