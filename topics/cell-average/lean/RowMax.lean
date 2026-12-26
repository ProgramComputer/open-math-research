import RowMaxTest
import RowBridge

/-!
If the x row had degree below n, multiplying it by X would give
another admissible test. This leaves the endpoint square unchanged
while decreasing the uniform mean square strictly. The residual of
the new square would be negative.
-/
noncomputable section
namespace CellAverage

variable {n : ℕ} {p : Poly} {f : RowFn} {a : ℝ}

private theorem trim_row (hp : Degree n p) :
    Degree (n-1) (fun w => p (fun i _ => if i < n then w i 0 else 0)) := by
  induction hp with
  | zero => exact .zero
  | step i j c _ _ ih =>
    by_cases h : i < n
    · simp only [ite_eq_left h]
      exact .step i 0 c (by omega) ih
    · simpa only [ite_eq_right h,mul_zero,zero_add] using ih

theorem RowDegree.drop (hf : RowDegree n f) (hz : f (entry n) = 0) :
    RowDegree (n-1) f := by
  have eq (u : ℕ → ℝ) : f u = f (fun i => if i < n then u i else 0) := by
    rw [← sub_eq_zero,← hf.row.sub]
    have c := hf.row.scale (u n) (entry n)
    rw [hz,mul_zero] at c
    refine Eq.trans (hf.same_on _ _ ?_) c
    intro i hi
    rcases lt_or_eq_of_le hi with lt|rfl
    · simp [entry,lt,lt.ne]
    simp [entry]
  unfold RowDegree
  have h := trim_row hf.rowX
  change Degree (n-1) (fun w => f (fun i => if i < n then w i 0 else 0)) at h
  simp_rw [← eq] at h
  exact h

def rowShift (f : RowFn) : RowFn := fun w => f (fun i => w (i+1))

theorem RowDegree.shift (hf : RowDegree n f) : RowDegree (n+1) (rowShift f) := by
  have eq : rowShift f = rowLinear 0 f := by
    funext w
    simp [rowShift,rowLinear]
  rw [eq]
  exact hf.linear _

theorem RowDegree.side_square (hf : RowDegree n f) (a : ℝ) :
    residual 1 a (square (rowXPoly f)) = rowMul f f (sideMoment a) := by
  change residual 1 a (product (rowXPoly f) (rowXPoly f)) = _
  rw [(hf.rowX.product hf.rowX).residual]
  have e (i : ℕ) : CellAverage.mono 1 a i 0 = sideMoment a i := by
    have t : moment 0 = 1 := by norm_num [moment,endPt]
    unfold CellAverage.mono sideMoment
    rw [t]
    ring
  simp only [product,rowXPoly,rowMul,Nat.add_zero,e]

theorem RowDegree.shift_square_gap (hf : RowDegree n f) (a : ℝ) :
    residual 1 a (square (rowXPoly f)) - residual 1 a (square (rowXPoly (rowShift f))) =
      rowMul f f lobattoMoment := by
  rw [hf.side_square,hf.shift.side_square]
  unfold rowMul rowShift
  rw [← hf.row.sub]
  congr 1
  funext i
  dsimp only
  rw [← hf.row.sub]
  congr 1
  funext j
  rw [show i+1+(j+1) = i+j+2 by omega,side_difference]

theorem RowDegree.max_lead (hn : 0 < n) (hf : RowDegree n f) (ne : f ≠ 0)
    (vanish : residual 1 a (square (rowXPoly f)) = 0)
    (psd : ∀ p, Degree n p → 0 ≤ residual 1 a (square p)) :
    f (entry n) ≠ 0 := by
  intro z
  have d : RowDegree n (rowShift f) := (hf.drop z).shift.mono (by omega)
  have gap := lobatto_positive _ _ (hf.mul hf) (hf.mul_ne_zero hf ne ne)
    (fun x _ => by rw [hf.evalMul hf]; exact mul_self_nonneg _)
  rw [← hf.shift_square_gap a,vanish,zero_sub] at gap
  exact (neg_pos.mp gap).not_ge (psd _ d.rowX)

theorem via_row_max : RowMaxTest := by
  intro n a f g v hn hf norm ann psd hg ng gauss hv
  have ne : f ≠ 0 := by
    intro z
    rw [z] at norm
    exact zero_ne_one norm
  have lead := hf.max_lead hn ne (ann _ hf.rowX) psd
  exact via_row_bridge n a f g v hn hf lead ann hg ng gauss hv

end CellAverage
