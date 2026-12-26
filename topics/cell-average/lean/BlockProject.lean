import BlockTest
import MaxVariation

/-!
A residual moment is zero if either exponent is odd. In a mixed
product with the chosen parity, only the matching parity of the
second factor contributes. This extends stationarity to all tests.
-/
noncomputable section
namespace CellAverage
open Finset

def blockPart (n : ℕ) (p : Poly) : Poly :=
  fun w => p (fun i j => if i%2 = n%2 ∧ j%2 = 0 then w i j else 0)

variable {n k : ℕ} {p q : Poly} {u a : ℝ}

theorem Block.congr (h : Block n p) (d : Degree k p) {v w : Table}
    (e : ∀ i j, i%2 = n%2 → j%2 = 0 → v i j = w i j) : p v = p w := by
  rw [← d.expand v,← d.expand w]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hi : i%2 = n%2
  · by_cases hj : j%2 = 0
    · rw [e i j hi hj]
    rw [h i j (.inr hj),zero_mul,zero_mul]
  rw [h i j (.inl hi),zero_mul,zero_mul]

theorem Degree.blockPart (d : Degree k p) (n : ℕ) :
    Degree k (CellAverage.blockPart n p) := by
  induction d with
  | zero => exact .zero
  | @step p i j c ij _ ih =>
    unfold CellAverage.blockPart at ih ⊢
    by_cases h : i%2 = n%2 ∧ j%2 = 0
    · simp only [ite_eq_left h]
      exact .step i j c ij ih
    simpa only [ite_eq_right h,mul_zero,zero_add] using ih

theorem blockPart_mem (d : Degree k p) (n : ℕ) : Block n (blockPart n p) := by
  intro i j v
  unfold coeff blockPart
  apply d.vanish
  intro r s _
  split
  · rename_i h
    by_cases a : r = i
    · have b : s ≠ j := by omega
      simp [entry,b]
    simp [entry,a]
  rfl

theorem Block.combine (h : Block n p) (g : Block n q) (t : ℝ) :
    Block n (fun v => p v + t*q v) := by
  intro i j e
  change coeff p i j + t * coeff q i j = 0
  rw [h i j e,g i j e,mul_zero,add_zero]

theorem Block.scale (h : Block n p) (t : ℝ) : Block n (fun v => t*p v) := by
  intro i j e
  change t * coeff p i j = 0
  rw [h i j e,mul_zero]

theorem Block.mix (h : Block n q) (dq : Degree n q) (p : Poly) (u a : ℝ) :
    product q (blockPart n p) (mono u a) = product q p (mono u a) := by
  apply h.congr dq
  intro i j e g
  unfold blockPart
  congr 1
  funext r s
  split
  · rfl
  rename_i bad
  by_cases x : (i+r)%2 = 0
  · have y : (j+s)%2 ≠ 0 := by omega
    simp [mono,moment,endPt,y]
  simp [mono,moment,endPt,x]

theorem Block.annihilate (h : Block n q) (dq : Degree n q)
    (psd : ∀ v, Degree n v → Block n v → 0 ≤ residual u a (square v))
    (z : residual u a (square q) = 0) (p : Poly) (dp : Degree n p) :
    residual u a (product q p) = 0 := by
  rw [(dq.product dp).residual,← h.mix dq,← (dq.product (dp.blockPart n)).residual]
  by_contra ne
  let b := residual u a (product q (blockPart n p))
  let c := residual u a (square (blockPart n p))
  let t := -(c+1)/(2*b)
  have d := psd _ ((dp.blockPart n).plus (dq.constMul t)) ((blockPart_mem dp n).combine h t)
  rw [(dp.blockPart n).residual_variation dq,z,mul_zero,add_zero] at d
  have g : t*(2*b) = -(c+1) := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) ne)
  change 0 ≤ c + 2*t*b at d
  linarith only [g,d]

end CellAverage
