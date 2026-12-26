import CancelRow

noncomputable section
namespace CellAverage

variable {n : ℕ} {c d e : ℝ}

theorem tilted_zero_index (h : ℝ) : tilted 0 h = rowUnit := by
  funext w
  unfold tilted legD capacity rowUnit
  norm_num [legendre,raiseTerm]
  ring

theorem first_column (c d : ℝ) (n i j : ℕ) (le : i+j < n+1) :
    rowYPoly (tilted (n+1) d) (tiltedTable c d i j) = 0 := by
  have h := tensor_orth c d i j 0 (n+1) (by omega)
  rw [tilted_zero_index] at h
  exact h

theorem first_endpoint (d : ℝ) (n i j : ℕ) :
    rowYPoly (tilted (n+1) d) (edgeTable i j) = endPt i * endPt (n+1+j) := by
  have h := tensor_ends 0 d i j 0 (n+1)
  rw [tilted_zero_index,zero_add] at h
  exact h

theorem even_degree (c d e : ℝ) (hn : 2 ≤ n) : Degree (n+1) (evenAux n c d e) := by
  have x := degree_tensor (tilted_degree n c) (show RowDegree 1 rowVar from row_atom le_rfl)
  have y := degree_tensor (tilted_degree (n-2) c) (tilted_degree 3 d)
  exact (((tilted_degree (n+1) d).rowY).minus (x.constMul _)).minus
    ((y.mono (show n-2+3 ≤ n+1 by omega)).constMul _)

theorem even_cancel (c d e : ℝ) (hn : 2 ≤ n) (even : n%2 = 0) (i j : ℕ) (ij : i+j ≤ n-1) :
    evenAux n c d e (tiltedTable c d i j) = c*d*evenAux n c d e (edgeTable i j) := by
  unfold evenAux
  rw [first_column _ _ _ _ _ (by omega), ← tilted_one d,
    tensor_orth _ _ _ _ _ _ (by omega),tensor_orth _ _ _ _ _ _ (by omega),
    first_endpoint,tensor_ends,tensor_ends]
  rw [end_move n 0 i even,end_move (n-2) 0 i (by omega),end_move (n+1) 1 j (by omega),
    end_move 3 1 j rfl,zero_add]
  ring

end CellAverage
