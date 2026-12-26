import RowCardinal
import NodeDet

/-!
At a root s of f the auxiliary equation is exactly g(Y)=0. Also
the Y divided difference of f is zero. This makes the determinant
a product of the two univariate quotients for either parity choice.
-/
noncomputable section
namespace CellAverage

variable {n : ℕ} {f g v : RowFn} {a s r : ℝ}

theorem rowAux_degree (hf : RowDegree n f) (hg : RowDegree (n+1) g) (hv : RowDegree 1 v) :
    Degree (n+1) (rowAux f g v) := hg.rowY.plus (hf.rowX.product hv.rowY)

theorem rowAux_val (hf : RowDegree n f) (hv : RowDegree 1 v) (hs : rowVal f s = 0)
    (g : RowFn) (r : ℝ) : val (rowAux f g v) s r = rowVal g r := by
  change val (rowYPoly g) s r + val (product (rowXPoly f) (rowYPoly v)) s r = _
  rw [hf.rowX.evalProduct hv.rowY,rowX_val,rowY_val g,hs,zero_mul,add_zero]

theorem rowAux_dy (hf : Row f) (hv : Row v) (hs : rowVal f s = 0)
    (g : RowFn) (r : ℝ) : dy s r (rowAux f g v) = rowYPoly (rowDiv r g) := by
  funext w
  let u := difference r (fun j => w 0 j)
  simp only [dy,rowAux,rowYPoly,product,rowXPoly,Nat.add_zero,Nat.zero_add]
  change g (fun j => s^0 * u j) + f (fun i => v (fun j => s^i * u j)) = g u
  simp only [pow_zero,one_mul,fun i => hv.scale (s^i) u]
  have eq : f (fun i => s^i * v u) = v u * rowVal f s := by
    simp_rw [mul_comm _ (v u)]
    exact hf.scale _ _
  rw [eq,hs,mul_zero,add_zero]

theorem rowAux_det (hf : Row f) (hv : Row v) (hs : rowVal f s = 0)
    (hg : Row g) (r : ℝ) : detPoly (rowXPoly f) (rowAux f g v) s r =
      product (rowXPoly (rowDiv s f)) (rowYPoly (rowDiv r g)) := by
  have dy0 : dy s r (rowXPoly f) = 0 := by
    funext w
    simp only [dy,rowXPoly,difference,mul_zero,hf.zeros,Pi.zero_apply]
  have d : product (dx s (rowAux f g v)) 0 = 0 := by
    funext w
    have δ (i : ℕ) : difference s (fun _ => 0) i = 0 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [difference,ih,mul_zero,add_zero]
    simp only [product,dx,rowAux,rowYPoly,rowXPoly,Pi.zero_apply,δ,hg.zeros,hv.zeros,hf.zeros,
      add_zero]
  unfold detPoly
  rw [rowAux_dy hf hv hs g r,dy0,d]
  simp only [Pi.zero_apply,sub_zero]
  rfl

theorem rowPair_residual (hf : RowDegree n f) {k : ℕ} (hg : RowDegree k g) (a : ℝ) :
    residual 1 a (product (rowXPoly f) (rowYPoly g)) = f (sideMoment a) * g moment := by
  rw [(hf.rowX.product hg.rowY).residual]
  have eq (i j : ℕ) : mono 1 a i j = sideMoment a i * moment j := by
    unfold mono sideMoment
    ring
  change f (fun i => g (fun j => mono 1 a (i+0) (0+j))) = _
  simp only [Nat.add_zero,Nat.zero_add,eq,fun i => hg.row.scale (sideMoment a i) moment]
  simp_rw [mul_comm _ (g moment)]
  exact hf.row.scale _ _

theorem rowAux_signed (hf : RowDegree n f) (hg : RowDegree (n+1) g) (hv : RowDegree 1 v)
    (hs : rowVal f s = 0)
    (fx : 0 < rowDeriv f s * rowDiv s f (sideMoment a))
    (gy : 0 < rowDeriv g r * rowDiv r g moment) :
    0 < signedJac 1 a (rowXPoly f) (rowAux f g v) s r := by
  rw [signedJac,← det_self hf.rowX (rowAux_degree hf hg hv),
    rowAux_det hf.row hv.row hs hg.row r,
    (hf.div s).rowX.evalProduct (hg.div r).rowY,rowX_val,rowY_val,rowDiv_self,rowDiv_self,
    rowPair_residual (hf.div s) (hg.div r),mul_mul_mul_comm]
  exact mul_pos fx gy

end CellAverage
