import Difference
import SwapRule

/-!
A univariate polynomial acts on one sequence of moments. Placing that
sequence in the first column or the first row gives a polynomial in X
or Y in the notation of NodeTest.
-/
noncomputable section
namespace CellAverage

def rowXPoly (f : RowFn) : Poly := fun w => f (fun i => w i 0)
def rowYPoly (f : RowFn) : Poly := fun w => f (fun i => w 0 i)
def rowVal (f : RowFn) (x : ℝ) := f (fun i => x^i)
def rowDeriv (f : RowFn) (x : ℝ) := f (fun i => (i:ℝ) * x^(i-1))
def RowDegree (n : ℕ) (f : RowFn) := Degree n (rowXPoly f)
def rowMul (f g : RowFn) : RowFn := fun w => f (fun i => g (fun j => w (i+j)))
def rowDiv (r : ℝ) (f : RowFn) : RowFn := fun w => f (difference r w)
/-- Multiplication by the monic linear polynomial with zero r. -/
def rowLinear (r : ℝ) (f : RowFn) : RowFn :=
  fun w => f (fun i => w (i+1) - r*w i)

variable {k n : ℕ} {f g : RowFn} {r : ℝ}

theorem RowDegree.rowX (hf : RowDegree n f) : Degree n (rowXPoly f) := hf
theorem RowDegree.rowY (hf : RowDegree n f) : Degree n (rowYPoly f) := hf.rowX.swap

theorem RowDegree.row (hf : RowDegree n f) : Row f := by
  simpa only [rowXPoly, mul_one] using hf.rowX.rowX (fun _ => 1)

theorem rowX_val (f : RowFn) (x y : ℝ) : val (rowXPoly f) x y = rowVal f x := by
  simp only [val,rowXPoly,rowVal,pow_zero,mul_one]

theorem rowY_val (f : RowFn) (x y : ℝ) : val (rowYPoly f) x y = rowVal f y := by
  simp only [val,rowYPoly,rowVal,pow_zero,one_mul]

theorem rowX_partialX (f : RowFn) (x y : ℝ) :
    partialX (rowXPoly f) x y = rowDeriv f x := by
  simp only [partialX,rowXPoly,rowDeriv,pow_zero,mul_one]

theorem rowY_partialY (f : RowFn) (x y : ℝ) :
    partialY (rowYPoly f) x y = rowDeriv f y := by
  simp only [partialY,rowYPoly,rowDeriv,pow_zero,one_mul]

theorem Row.zeros (hf : Row f) : f (fun _ => 0) = 0 := by
  simpa only [zero_mul] using hf.scale 0 (fun _ => 0)

theorem Row.rowX_partialY (hf : Row f) (x y : ℝ) : partialY (rowXPoly f) x y = 0 := by
  simp only [partialY,rowXPoly,Nat.cast_zero,zero_mul,mul_zero,hf.zeros]

theorem Row.rowY_partialX (hf : Row f) (x y : ℝ) : partialX (rowYPoly f) x y = 0 := by
  simp only [partialX,rowYPoly,Nat.cast_zero,zero_mul,hf.zeros]

theorem RowDegree.mono (hf : RowDegree n f) (h : n ≤ k) : RowDegree k f :=
  hf.rowX.mono h

theorem RowDegree.mul (hf : RowDegree n f) (hg : RowDegree k g) :
    RowDegree (n+k) (rowMul f g) := hf.rowX.product hg.rowX

theorem RowDegree.evalMul (hf : RowDegree n f) (hg : RowDegree k g) (x : ℝ) :
    rowVal (rowMul f g) x = rowVal f x * rowVal g x := by
  rw [← rowX_val _ x 1, ← rowX_val f x 1, ← rowX_val g x 1]
  exact hf.rowX.evalProduct hg.rowX x 1

theorem RowDegree.constant (c : ℝ) : RowDegree 0 (fun w => c * w 0) := by
  change Degree 0 (fun w => c * w 0 0)
  simpa only [add_zero] using Degree.step 0 0 c (by decide : 0+0 ≤ 0) Degree.zero

theorem RowDegree.div (hf : RowDegree n f) (r : ℝ) :
    RowDegree (n-1) (rowDiv r f) := hf.rowX.dx r

theorem RowDegree.linear (hf : RowDegree n f) (r : ℝ) :
    RowDegree (n+1) (rowLinear r f) := by
  have h : RowDegree 1 (fun w => w 1 - r * w 0) := by
    change Degree 1 (fun w => w 1 0 - r * w 0 0)
    simpa only [rowXPoly,one_mul,neg_mul,sub_eq_add_neg] using
      Degree.step 1 0 1 (by decide : 1+0 ≤ 1)
        (((RowDegree.constant (-r)).mono (by decide : 0 ≤ 1)).rowX)
  exact hf.mul h

private theorem divide_sequence (r : ℝ) (w : ℕ → ℝ) (i : ℕ) :
    difference r (fun j => w (j+1) - r*w j) i = w i - w 0 * r^i := by
  induction i with
  | zero => simp [difference]
  | succ i ih => rw [difference,ih,pow_succ]; ring

theorem Row.divide (hf : Row f) (r : ℝ) (w : ℕ → ℝ) :
    rowLinear r (rowDiv r f) w = f w - w 0 * rowVal f r := by
  unfold rowLinear rowDiv
  rw [show difference r (fun j => w (j+1) - r*w j) =
    (fun i => w i - w 0 * r^i) from funext (divide_sequence r w)]
  rw [hf.sub w (fun i => w 0 * r^i),hf.scale _ (fun i => r^i)]
  rfl

theorem Row.factor (hf : Row f) (hr : rowVal f r = 0) :
    rowLinear r (rowDiv r f) = f := by
  funext w
  rw [hf.divide,hr,mul_zero,sub_zero]

theorem rowDiv_linear (r : ℝ) (f : RowFn) : rowDiv r (rowLinear r f) = f := by
  funext w
  simp only [rowDiv,rowLinear,difference,add_sub_cancel_right]

theorem Row.evalLinear (hf : Row f) (r x : ℝ) :
    rowVal (rowLinear r f) x = (x-r) * rowVal f x := by
  unfold rowVal rowLinear
  rw [← hf.scale]
  congr 1
  funext i
  simp only [pow_succ]
  ring

theorem Row.evalDiv (hf : Row f) (r x : ℝ) :
    (x-r) * rowVal (rowDiv r f) x = rowVal f x - rowVal f r := by
  unfold rowDiv rowVal
  rw [← hf.scale,← hf.sub]
  congr 1
  funext i
  simpa using difference_value r x 1 i

theorem rowDiv_self (f : RowFn) (r : ℝ) :
    rowVal (rowDiv r f) r = rowDeriv f r := by
  unfold rowVal rowDiv rowDeriv
  congr 1
  funext i
  simpa using difference_self r 1 i

theorem Row.derivLinear (hf : Row f) (r x : ℝ) :
    rowDeriv (rowLinear r f) x = rowVal f x + (x-r) * rowDeriv f x := by
  unfold rowDeriv rowLinear rowVal
  rw [← hf.scale,← hf.add]
  congr 1
  funext i
  cases i with
  | zero => simp
  | succ i =>
    simp only [Nat.add_sub_cancel,pow_succ]
    push_cast
    ring

end CellAverage
