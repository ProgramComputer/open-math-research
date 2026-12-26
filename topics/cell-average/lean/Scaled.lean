import RowTrace
import ScaledTest

noncomputable section
namespace CellAverage

theorem scaled_pos {n : ℕ} {h : ℝ} (hn : 0 < n) (lt : h * capacity n < 1)
    {f : RowFn} (df : RowDegree n f) (ne : f ≠ 0) :
    0 < rowMul f f (scaledMoment h) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have e : rowMul f f (scaledMoment h) = rowMul f f moment - h * rowMul f f endPt := by
    have p (i : ℕ) : f (fun j => scaledMoment h (i+j)) =
        f (fun j => moment (i+j)) - h * f (fun j => endPt (i+j)) := by
      unfold scaledMoment
      rw [df.row.sub,df.row.scale]
    unfold rowMul
    simp_rw [p]
    rw [df.row.sub,df.row.scale]
  rw [e]
  have t := row_norm_pos df ne
  rcases le_total h 0 with neg|pos
  · have u : 0 ≤ rowMul f f endPt := by rw [end_pair m df.row]; positivity
    exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg neg u) t)
  have r := mul_lt_mul_of_pos_right lt t
  rw [mul_assoc,one_mul] at r
  exact sub_pos.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (row_trace m df) pos) r)

theorem scaled_test : ScaledTest := by
  intro n hn
  exact ⟨trial_edgeX n,trial_edgeY n,trial_area n,trial_block n,
    fun _ h _ f e => scaled_pos hn h f e⟩

#print axioms scaled_test
end CellAverage
