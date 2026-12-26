import MaxTest
import Difference

/-!
A square in the kernel kills every mixed product. Expanding
(p+t q)² leaves an affine inequality in t if the q² term vanishes.
-/
noncomputable section
namespace CellAverage

variable {n m : ℕ} {u a : ℝ} {q p : Poly}

theorem Degree.product_swap (dp : Degree n p) (dq : Degree m q) (w : Table) :
    CellAverage.product p q w = CellAverage.product q p w := by
  induction dp with
  | zero =>
    exact (dq.vanish (fun _ _ => 0) (fun _ _ _ => rfl)).symm
  | @step p i j c _ _ ih =>
    unfold CellAverage.product at ih ⊢
    dsimp only
    rw [dq.add (fun r s => c * w (r+i) (s+j)) (fun r s => p (fun k l => w (r+k) (s+l))),
      dq.scale _ (fun r s => w (r+i) (s+j)),ih]
    simp only [Nat.add_comm i,Nat.add_comm j]

theorem Degree.square_add_scale (dp : Degree n p) (dq : Degree n q)
    (t : ℝ) (w : Table) :
    square (fun v => p v + t*q v) w =
    square p w + 2*t*CellAverage.product q p w + t^2*square q w := by
  let P : Table := fun i j => p (fun r s => w (i+r) (j+s))
  let Q : Table := fun i j => q (fun r s => w (i+r) (j+s))
  have eq : p Q = q P := dp.product_swap dq w
  change (p (fun i j => P i j + t*Q i j) + t*q (fun i j => P i j + t*Q i j)) =
    p P + 2*t*q P + t^2*q Q
  rw [dp.add P (fun i j => t*Q i j),dq.add P (fun i j => t*Q i j),
    dp.scale t Q,dq.scale t Q,eq]
  ring

theorem Degree.residual_square (d : Degree n p) (u a : ℝ) :
    CellAverage.residual u a (square p) = square p (CellAverage.mono u a) :=
  (d.product d).residual u a

theorem Degree.residual_variation (dp : Degree n p) (dq : Degree n q)
    (u a t : ℝ) :
    CellAverage.residual u a (square (fun v => p v + t*q v)) =
      CellAverage.residual u a (square p) + 2*t*CellAverage.residual u a (CellAverage.product q p) +
      t^2*CellAverage.residual u a (square q) := by
  have d := dp.plus (dq.constMul t)
  rw [d.residual_square,dp.residual_square,(dq.product dp).residual,
    dq.residual_square]
  exact dp.square_add_scale dq _ _

theorem Degree.annihilate (dq : Degree n q)
    (psd : ∀ v, Degree n v → 0 ≤ CellAverage.residual u a (square v))
    (z : CellAverage.residual u a (square q) = 0) (p : Poly) (dp : Degree n p) :
    CellAverage.residual u a (CellAverage.product q p) = 0 := by
  by_contra ne
  let b := CellAverage.residual u a (CellAverage.product q p)
  let c := CellAverage.residual u a (square p)
  let t := -(c+1)/(2*b)
  have d := psd _ (dp.plus (dq.constMul t))
  rw [dp.residual_variation dq,z,mul_zero,add_zero] at d
  have nz : 2*b ≠ 0 := mul_ne_zero (by norm_num) ne
  have g : t*(2*b) = -(c+1) := div_mul_cancel₀ _ nz
  change 0 ≤ c + 2*t*b at d
  linarith only [g,d]

end CellAverage
