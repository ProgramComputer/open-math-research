import EvenAux

noncomputable section
namespace CellAverage

variable {n : ℕ} {c d e : ℝ}

theorem odd_degree (n : ℕ) (c d : ℝ) : Degree (n+1) (oddAux n c d) := by
  have h : Degree n (cornerKernel n c d) := rows_degree c d (by omega)
  have z : Degree (n+1) (fun w => cornerKernel n c d (fun i j => w i (j+1))) := by
    exact h.shiftBy ⟨0,1⟩
  exact ((tilted_degree (n+1) d).rowY.constMul _).plus (z.constMul _)

theorem odd_cancel (h : KernelRange n c d) (odd : n%2 = 1) (i j : ℕ) (ij : i+j ≤ n-1) :
    oddAux n c d (tiltedTable c d i j) = c*d*oddAux n c d (edgeTable i j) := by
  have m : (fun x y => tiltedTable c d i j x (y+1)) = tiltedTable c d i (j+1) := by
    funext x y
    unfold tiltedTable tiltShift
    rw [show y+1+j = y+(j+1) by omega]
  have g : (fun x y => edgeTable i j x (y+1)) = edgeTable i (j+1) := by
    funext x y
    unfold edgeTable
    rw [show y+1+j = y+(j+1) by omega]
  dsimp only [oddAux]
  rw [m,g,first_column _ _ _ _ _ (by omega),first_endpoint,corner_trace _ _ odd,
    corner_reproduces h odd (by omega),end_move (n+1) 0 j (by omega),zero_add]
  have z : endPt (1+(j+1)) = endPt j := by
    unfold endPt
    split_ifs <;> first | rfl | omega
  rw [z]
  ring

theorem auxiliary : AuxTest := by
  intro n u a e hn c d h
  unfold aux
  split
  · rename_i even
    have de := even_degree c d e hn
    exact ⟨de,fun _ df => cancel_aux de u a df (even_cancel c d e hn even)⟩
  · have odd : n%2 = 1 := by omega
    have de := odd_degree n c d
    exact ⟨de,fun _ df => cancel_aux de u a df (odd_cancel h odd)⟩

#print axioms auxiliary
end CellAverage
