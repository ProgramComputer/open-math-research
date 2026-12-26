import NodeDet

noncomputable section
namespace CellAverage

variable {n : ℕ} {p q b : Poly} {s r : ℝ}

theorem mono_diff (x : ℝ) (i j : ℕ) :
    ((i+j:ℕ):ℝ)*x^(i+j-1) = (i:ℝ)*x^(i-1)*x^j + (j:ℝ)*x^(j-1)*x^i := by
  cases i <;> cases j <;>
    simp only [Nat.cast_zero,zero_add,add_zero,
      Nat.add_succ,Nat.succ_sub_one,pow_add,pow_zero,zero_mul,mul_one]
  simp only [Nat.succ_eq_add_one, pow_succ]
  push_cast
  ring

theorem Degree.firstX (d : Degree n p) (z : Index) (x y : ℝ) :
    partialX (CellAverage.shiftBy p z) x y =
      partialX p x y * (x^z.1*y^z.2) + val p x y * ((z.1:ℝ)*x^(z.1-1)*y^z.2) := by
  induction d with
  | zero => simp [CellAverage.shiftBy,partialX,val]
  | step i j a _ _ ih =>
    dsimp only [CellAverage.shiftBy,partialX,val] at ih ⊢
    rw [ih,mono_diff,pow_add]
    ring

theorem Degree.firstY (d : Degree n p) (z : Index) (x y : ℝ) :
    partialY (CellAverage.shiftBy p z) x y =
      partialY p x y * (x^z.1*y^z.2) + val p x y * (x^z.1*((z.2:ℝ)*y^(z.2-1))) := by
  induction d with
  | zero => simp [CellAverage.shiftBy,partialY,val]
  | step i j a _ _ ih =>
    dsimp only [CellAverage.shiftBy,partialY,val] at ih ⊢
    rw [ih,mono_diff,pow_add]
    ring

def jet (q : Poly) (x y : ℝ) : Table := fun i j =>
  partialX q x y * (x^i*((j:ℝ)*y^(j-1))) - partialY q x y * ((i:ℝ)*x^(i-1)*y^j)

theorem eval_jet (q : Poly) (d : Degree n p) (x y : ℝ) :
    p (jet q x y) = jac q p x y := by
  induction d with
  | zero => simp [jac,partialX,partialY]
  | step i j a _ _ ih =>
    dsimp only [jac,partialX,partialY,jet] at ih ⊢
    rw [ih]
    ring

theorem shift_jet (q : Poly) (d : Degree n p) (zero : val p s r = 0) (z : Index) :
    shiftBy p z (jet q s r) = jac q p s r * (s^z.1*r^z.2) := by
  rw [eval_jet q (d.shiftBy z)]
  unfold jac
  rw [d.firstX,d.firstY,zero]
  ring

end CellAverage
