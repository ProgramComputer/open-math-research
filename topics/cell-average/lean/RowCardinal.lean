import RowMoment
import RowStartTest

/-!
Write Q for the quotient of f by X-r at a root r. Orthogonality
gives μ(XQh)=r μ(Qh), hence μ(Qh)=h(r)μ(Q). Taking h=Q proves
the weight sign for Gaussian nodes. For Lobatto interiors take
h=(1-X²)Q so that the endpoint subtraction disappears.
-/
noncomputable section
namespace CellAverage

variable {n k : ℕ} {f g : RowFn} {μ : ℕ → ℝ} {a r : ℝ}

theorem RowDegree.same_on (hf : RowDegree n f) (u v : ℕ → ℝ)
    (h : ∀ i ≤ n, u i = v i) : f u = f v := by
  rw [← sub_eq_zero,← hf.row.sub]
  exact hf.vanish _ (fun i hi => sub_eq_zero.mpr (h i hi))

theorem RowDegree.cardinal_power (hf : RowDegree n f) (hr : rowVal f r = 0)
    (h : ∀ i < k, f (fun j => μ (j+i)) = 0) (i : ℕ) (hi : i ≤ k) :
    rowDiv r f (fun j => μ (j+i)) = rowDiv r f μ * r^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have q := h i hi
    rw [← hf.row.factor hr] at q
    unfold rowLinear at q
    simp only [show ∀ j : ℕ, j + 1 + i = j + (i+1) from fun _ => by omega] at q
    rw [(hf.div r).row.sub (fun j => μ (j+(i+1))) (fun j => r * μ (j+i)),
      (hf.div r).row.scale r (fun j => μ (j+i)),ih (by omega)] at q
    rw [sub_eq_zero.mp q,pow_succ]
    ring

theorem RowDegree.cardinal (hf : RowDegree n f) (hr : rowVal f r = 0)
    (h : ∀ i < k, f (fun j => μ (j+i)) = 0) (hg : RowDegree k g) :
    rowMul (rowDiv r f) g μ = rowDiv r f μ * rowVal g r := by
  rw [rowMul,(hf.div r).row.swap_apply hg.row (fun i j => μ (i+j)),
    rowVal,← hg.row.scale]
  exact hg.same_on _ _ (hf.cardinal_power hr h)

theorem RowDegree.gauss_sign (hf : RowDegree (n+1) f) (hne : f ≠ 0)
    (h : ∀ i < n+1, f (fun j => moment (j+i)) = 0) (hr : rowVal f r = 0) :
    0 < rowDeriv f r * rowDiv r f moment := by
  have q : RowDegree n (rowDiv r f) := hf.div r
  have e := hf.row.div_ne_zero hne hr
  have z := moment_positive (n+n) _ (q.mul q) (q.mul_ne_zero q e e)
    (fun x _ => by rw [q.evalMul q]; exact mul_self_nonneg _)
  rw [hf.cardinal hr (fun i (hi : i < n) => h i (by omega)) q,rowDiv_self,mul_comm] at z
  exact z

theorem side_difference (a : ℝ) (i : ℕ) :
    sideMoment a i - sideMoment a (i+2) = lobattoMoment i := by
  have e : endPt (i+2) = endPt i := by
    unfold endPt
    rw [show (i+2)%2 = i%2 by omega]
  unfold sideMoment lobattoMoment
  rw [e]
  ring

theorem Row.lobatto_orthogonal (hf : Row f)
    (h : ∀ i ≤ n+1, f (fun j => sideMoment a (j+i)) = 0) :
    ∀ i < n, f (fun j => lobattoMoment (j+i)) = 0 := by
  intro i hi
  simp_rw [← side_difference a,add_assoc]
  rw [hf.sub (fun j => sideMoment a (j+i)) (fun j => sideMoment a (j+(i+2))),
    h i (by omega),h (i+2) (by omega),sub_zero]

theorem RowDegree.lobatto_sign (hn : 0 < n) (hf : RowDegree n f) (hne : f ≠ 0)
    (h : ∀ i ≤ n, f (fun j => sideMoment a (j+i)) = 0)
    (hr : rowVal f r = 0) (lr : |r| < 1) :
    0 < rowDeriv f r * rowDiv r f (sideMoment a) := by
  have q := hf.div r
  have e := hf.row.div_ne_zero hne hr
  have z := lobatto_positive _ _ (q.mul q) (q.mul_ne_zero q e e)
    (fun x _ => by rw [q.evalMul q]; exact mul_self_nonneg _)
  have eq : rowMul (rowDiv r f) (rowMul (rowDiv r f) rowDensity) (sideMoment a) =
      rowMul (rowDiv r f) (rowDiv r f) lobattoMoment := by
    unfold rowMul rowDensity
    simp only [Nat.add_zero,← Nat.add_assoc,side_difference]
  rw [← eq,hf.cardinal hr (fun i (hi : i < n+1) => h i (by omega))
    ((q.mul rowDensity_degree).mono (by omega)),q.evalMul rowDensity_degree,rowDiv_self] at z
  rw [rowDensity_val,← mul_assoc,mul_comm (rowDiv r f (sideMoment a))] at z
  have h0 : 0 ≤ 1-r^2 := by
    rw [← sq_abs]
    exact sub_nonneg.mpr (pow_le_one₀ (abs_nonneg _) lr.le)
  exact pos_of_mul_pos_left z h0

end CellAverage
