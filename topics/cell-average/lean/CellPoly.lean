import CellQuestion
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace CellAverage
variable {k l : ℕ} {p q : Poly}

theorem Degree.scale (hp : Degree k p) (a : ℝ) (w : Table) :
    p (fun i j => a * w i j) = a * p w := by
  induction hp with
  | zero => exact (mul_zero a).symm
  | step i j c _ _ ih => dsimp only; rw [ih]; ring

theorem Degree.add (hp : Degree k p) (v w : Table) :
    p (fun i j => v i j + w i j) = p v + p w := by
  induction hp with
  | zero => exact (add_zero _).symm
  | step i j c _ _ ih => dsimp only; rw [ih]; ring

theorem Degree.vanish (hp : Degree k p) (v : Table)
    (h : ∀ i j, i + j ≤ k → v i j = 0) : p v = 0 := by
  induction hp with
  | zero => rfl
  | step i j c d _ ih => dsimp only; rw [h i j d, ih, mul_zero, add_zero]

theorem Degree.mono (hp : Degree k p) (d : k ≤ l) : Degree l p := by
  induction hp with
  | zero => exact .zero
  | step i j a h _ ih => exact .step i j a (h.trans d) ih

theorem Degree.plus (hp : Degree k p) (hq : Degree k q) :
    Degree k (fun w => p w + q w) := by
  induction hp with
  | zero => simpa only [zero_add] using hq
  | step i j a h _ ih =>
    simp only [add_assoc]
    exact .step i j a h ih

def product (p q : Poly) : Poly :=
  fun w => p (fun i j => q (fun r s => w (i+r) (j+s)))

theorem Degree.product (hp : Degree k p) (hq : Degree l q) :
    Degree (k+l) (CellAverage.product p q) := by
  unfold CellAverage.product
  induction hp with
  | zero => exact .zero
  | step i j a h _ ih =>
    apply Degree.plus _ ih
    clear ih
    induction hq with
    | zero => simp only [mul_zero]; exact .zero
    | step r s b d _ ih =>
      simp only [mul_add a (b * _), ← mul_assoc a b]
      exact .step (i+r) (j+s) (a*b) (by omega) ih

theorem Degree.sq (hp : Degree (k/2) p) : Degree k (square p) :=
  (hp.product hp).mono (by omega)

theorem Degree.evalProduct (hp : Degree k p) (hq : Degree l q) (x y : ℝ) :
    val (CellAverage.product p q) x y = val p x y * val q x y := by
  unfold val CellAverage.product
  have aux (i j : ℕ) :
      q (fun r s => x^(i+r) * y^(j+s)) = q (fun r s => x^r * y^s) * (x^i * y^j) := by
    rw [mul_comm, ← hq.scale]
    congr 1
    funext r s
    simp only [pow_add]
    ring
  simp_rw [aux]
  rw [hp.scale, mul_comm]

theorem Degree.evalSquare (hp : Degree k p) (x y : ℝ) :
    val (square p) x y = val p x y ^ 2 := by
  rw [pow_two]
  exact hp.evalProduct hp x y

theorem Degree.positiveSquare (hp : Degree (k/2) p) : positive k (square p) := by
  refine ⟨hp.sq, ?_⟩
  intro x y _ _ _ _
  rw [hp.evalSquare]
  exact sq_nonneg _

end CellAverage
