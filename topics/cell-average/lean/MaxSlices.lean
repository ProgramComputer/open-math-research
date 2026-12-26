import BlockBound
import RowMax

/-!
At the one-sided parameter, the residual of a square is the uniform
average of nonnegative one-variable slice energies. A zero average
therefore forces every slice into the one-variable kernel.
-/
noncomputable section
namespace CellAverage

def rowAt (p : Poly) (s : ℝ) := sliceX p (fun j => s^j)
def sliceEnergy (p : Poly) (a : ℝ) := sliceY (square p) (sideMoment a)

variable {n : ℕ} {p : Poly} {a : ℝ}

theorem Degree.rowAt (d : Degree n p) (s : ℝ) : RowDegree n (CellAverage.rowAt p s) :=
  d.sliceX _

theorem slice_energy_val (d : Degree n p) (s a : ℝ) :
    rowVal (sliceEnergy p a) s = rowMul (rowAt p s) (rowAt p s) (sideMoment a) := by
  unfold rowVal sliceEnergy sliceY square rowMul rowAt sliceX
  congr 1
  funext i j
  dsimp only
  rw [mul_comm _ (s^j),← d.scale]
  congr 1
  funext r t
  simp only [pow_add]
  ring

theorem slice_energy_mean (d : Degree n p) (a : ℝ) :
    sliceEnergy p a moment = residual 1 a (square p) := by
  rw [d.residual_square]
  unfold sliceEnergy sliceY
  congr 1
  funext i j
  unfold sideMoment mono
  ring

theorem row_side_nonneg (hn : 0 < n) (da : 0 ≤ a) (cap : 2*a*capacity n ≤ 1)
    {f : RowFn} (hf : RowDegree n f) : 0 ≤ rowMul f f (sideMoment a) := by
  have e : rowMul f f (sideMoment a) = rowMul f f moment - 2*a * rowMul f f endPt := by
    unfold rowMul
    rw [← hf.row.scale,← hf.row.sub]
    congr 1
    funext i
    rw [← hf.row.scale,← hf.row.sub]
    congr 1
    funext j
    unfold sideMoment
    ring
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [e]
  apply sub_nonneg.mpr
  have z := mul_le_mul_of_nonneg_left (row_trace k hf) (by positivity : 0 ≤ 2*a)
  exact z.trans (by rw [← mul_assoc]; exact mul_le_of_le_one_left (row_norm hf) cap)

theorem side_psd (hn : 0 < n) (da : 0 ≤ a) (cap : 2*a*capacity n ≤ 1)
    (p : Poly) (d : Degree n p) : 0 ≤ residual 1 a (square p) := by
  rw [← slice_energy_mean d]
  by_cases z : sliceEnergy p a = 0
  · rw [z]; exact le_rfl
  apply le_of_lt
  apply moment_positive _ (sliceEnergy p a) (d.half_twice.sq.sliceY _) z
  intro s _
  rw [slice_energy_val d]
  exact row_side_nonneg hn da cap (d.rowAt s)

theorem side_zero_slices (hn : 0 < n) (da : 0 ≤ a) (cap : 2*a*capacity n ≤ 1)
    (d : Degree n p) (z : residual 1 a (square p) = 0) (s : ℝ) :
    residual 1 a (square (rowXPoly (rowAt p s))) = 0 := by
  have e : sliceEnergy p a = 0 := by
    by_contra ne
    rw [← slice_energy_mean d] at z
    apply (moment_positive _ (sliceEnergy p a) (d.half_twice.sq.sliceY _) ne ?_).ne' z
    intro y _
    rw [slice_energy_val d]
    exact row_side_nonneg hn da cap (d.rowAt y)
  rw [(d.rowAt s).side_square,← slice_energy_val d,e]
  rfl

end CellAverage
