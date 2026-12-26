import NodeTest
import Constraints

noncomputable section
namespace CellAverage

theorem difference_value (s x y : ℝ) (i : ℕ) :
    (x-s) * difference s (fun h => x^h*y) i = (x^i-s^i)*y := by
  induction i with
  | zero => simp [difference]
  | succ i ih =>
    rw [difference,mul_add, mul_left_comm _ s,ih,pow_succ,pow_succ]
    ring

theorem difference_self (s y : ℝ) (i : ℕ) :
    difference s (fun h => s^h*y) i = (i:ℝ) * s^(i-1)*y := by
  induction i with
  | zero => simp [difference]
  | succ i ih =>
    rw [difference,ih,Nat.add_sub_cancel]
    push_cast
    cases i with
    | zero => ring
    | succ i => rw [Nat.add_sub_cancel,pow_succ]; push_cast; ring

theorem dx_self (p : Poly) (s r : ℝ) : val (dx s p) s r = partialX p s r := by
  unfold val dx partialX
  simp_rw [difference_self]

theorem dy_self (p : Poly) (s r : ℝ) : val (dy s r p) s r = partialY p s r := by
  unfold val dy partialY
  simp only [pow_zero,one_mul]
  have e (j : ℕ) : difference r (fun h => r^h) j = (j:ℝ) * r^(j-1) := by
    simpa using difference_self r 1 j
  simp_rw [e]


variable {k : ℕ} {p : Poly}

theorem Degree.constMul (h : Degree k p) (c : ℝ) : Degree k (fun w => c*p w) := by
  induction h with
  | zero => simp only [mul_zero]; exact .zero
  | step i j a d _ ih =>
    simp only [mul_add c (a * _), ← mul_assoc c a]
    exact .step _ _ (c*a) d ih

theorem Degree.dx (hp : Degree k p) (s : ℝ) : Degree (k-1) (CellAverage.dx s p) := by
  induction hp with
  | zero => exact .zero
  | step i j a d _ ih =>
    apply Degree.plus _ ih
    apply Degree.constMul (c:=a)
    change Degree (k-1) (fun w => difference s (fun h => w h j) i)
    induction i with
    | zero => exact .zero
    | succ i h =>
      rw [show (fun w : Table => difference s (fun a => w a j) (i+1)) =
          (fun w : Table => 1 * w i j + s * difference s (fun a => w a j) i) by
            simp only [difference,one_mul]]
      exact .step i j 1 (by omega) ((h (by omega)).constMul s)

theorem Degree.dy (hp : Degree k p) (s r : ℝ) :
    Degree (k-1) (CellAverage.dy s r p) := by
  induction hp with
  | zero => exact .zero
  | step i j a d _ ih =>
    apply Degree.plus _ ih
    apply Degree.constMul (c:=a)
    apply Degree.constMul (c:=s^i)
    induction j with
    | zero => exact .zero
    | succ j h =>
      rw [show (fun w : Table => difference r (fun a => w 0 a) (j+1)) =
          (fun w : Table => 1 * w 0 j + r * difference r (fun a => w 0 a) j) by
            simp only [difference,one_mul]]
      exact .step 0 j 1 (by omega) ((h (by omega)).constMul r)
end CellAverage
