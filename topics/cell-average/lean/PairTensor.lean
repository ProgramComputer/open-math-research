import AuxTest
import Tilted

noncomputable section
namespace CellAverage

variable {n m : ℕ} {p q : Poly} {f g : RowFn}

theorem Degree.minus (d : Degree n p) (h : Degree n q) :
    Degree n (fun w => p w - q w) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using d.plus (h.constMul (-1))

theorem degree_tensor (hf : RowDegree n f) (hg : RowDegree m g) :
    Degree (n+m) (tensorRow f g) := by
  have e : tensorRow f g = product (rowXPoly f) (rowYPoly g) := by
    funext w
    simp only [tensorRow,product,rowXPoly,rowYPoly,add_zero,zero_add]
  rw [e]
  exact hf.rowX.product hg.rowY

theorem tensor_value (hf : Row f) (hg : Row g) (a b : ℕ → ℝ) :
    tensorRow f g (fun i j => a i*b j) = f a * g b := by
  unfold tensorRow
  simp_rw [hg.scale]
  rw [mul_comm,← hf.scale]
  congr 1
  funext i
  rw [mul_comm]

theorem end_degree (n : ℕ) (h : ℝ) : RowDegree n (endKernel n h) :=
  (der_degree n).times _

def tiltShift (h : ℝ) (i : ℕ) (j : ℕ) := scaledMoment h (j+i)

theorem end_reproduces (i j : ℕ) (c : ℝ) (lc : c*capacity j < 1) (ij : i ≤ j+1) :
    endKernel j c (tiltShift c i) = endPt (j+i) := by
  unfold endKernel tiltShift scaledMoment
  have h := (der_degree j).row
  rw [h.sub,h.scale,derivative_rep _ _ ij,der_endpoint]
  have nz : 1-c*capacity j ≠ 0 := (sub_pos.mpr lc).ne'
  field_simp

theorem end_endpoint (i j : ℕ) (c : ℝ) :
    endKernel j c (fun k => endPt (k+i)) =
      endPt (j+i) * endKernel j c (fun _ => 1) := by
  unfold endKernel
  rw [der_endpoint]
  have h : legD j (fun _ => 1) = capacity j := by
    unfold legD
    simpa only [mul_one] using leg_derivative j
  rw [h]
  ring

theorem end_move (a i j : ℕ) (h : a%2 = i%2) : endPt (a+j) = endPt (i+j) := by
  unfold endPt
  split_ifs <;> first | rfl | omega

end CellAverage
