import RowBridgeTest
import RowSkew

/-!
Test the original residual against powers of X. The odd polynomial
argument in RowSkew gives the last moment from the leading coefficient
of f, with no assumption on the leading form of the auxiliary equation.
-/
noncomputable section
namespace CellAverage

variable {n : ℕ} {f : RowFn} {a : ℝ}

theorem RowDegree.side_ann (hf : RowDegree n f)
    (ann : ∀ p, Degree n p → residual 1 a (product (rowXPoly f) p) = 0) :
    ∀ i ≤ n, f (fun j => sideMoment a (j+i)) = 0 := by
  intro i hi
  have p : Degree n (fun w => w i 0) := by
    simpa only [add_zero,one_mul] using Degree.step i 0 1 hi Degree.zero
  have e := ann _ p
  rw [(hf.rowX.product p).residual] at e
  change f (fun j => CellAverage.mono 1 a (j+i) 0) = 0 at e
  have z (k : ℕ) : CellAverage.mono 1 a k 0 = sideMoment a k := by
    have t : moment 0 = 1 := by norm_num [moment,endPt]
    unfold CellAverage.mono sideMoment
    rw [t]
    ring
  simpa only [z] using e

theorem via_row_bridge : RowBridgeTest := by
  intro n a f g v hn hf lead ann hg ng gauss hv
  have nf : f ≠ 0 := fun e => lead (by rw [e]; rfl)
  exact via_row_start n a f g v hn hf nf (hf.side_extra lead (hf.side_ann ann))
    hg ng gauss hv

end CellAverage
