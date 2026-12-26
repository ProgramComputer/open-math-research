import PairTensor

noncomputable section
namespace CellAverage

variable {m n : ℕ} {c d : ℝ}

theorem rows_degree (c d : ℝ) (e : 2*m ≤ n) : Degree n (rowsTo n c d m) := by
  induction m with
  | zero =>
    rw [rowsTo]
    exact (degree_tensor (end_degree 0 c) (end_degree n d)).mono (by omega)
  | succ m ih =>
    rw [rowsTo]
    apply Degree.minus
    · apply Degree.plus (ih (by omega))
      exact (degree_tensor (end_degree _ _) (end_degree _ _)).mono (by omega)
    exact (degree_tensor (end_degree _ _) (end_degree _ _)).mono (by omega)

def tiltedTable (c d : ℝ) (i j : ℕ) : Table :=
  fun x y => tiltShift c i x * tiltShift d j y

def edgeTable (i j : ℕ) : Table :=
  fun x y => endPt (x+i)*endPt (y+j)

/-- The partial sum integrates as though its x factor were the last
kernel. Once the y degree is too high, the x difference vanishes. -/
theorem partial_telescope (h : KernelRange n c d)
    (e : 2*m < n) {i j : ℕ} (ij : i+j ≤ n) :
    rowsTo n c d m (tiltedTable c d i j) = endKernel (2*m) c (tiltShift c i) * endPt (n+j) := by
  have t (a b : ℕ) : tensorRow (endKernel a c) (endKernel b d) (tiltedTable c d i j) =
      endKernel a c (tiltShift c i)*endKernel b d (tiltShift d j) :=
    tensor_value (end_degree _ _).row (end_degree _ _).row _ _
  induction m with
  | zero =>
    simp only [rowsTo,t,mul_zero,end_reproduces j n d (h.2 _ le_rfl) (by omega)]
  | succ m ih =>
    simp only [rowsTo,t,ih (by omega)]
    by_cases s : i < 2*(m+1)
    · rw [end_reproduces i (2*m) c (h.1 _ (by omega)) (by omega),
        end_reproduces i (2*(m+1)) c (h.1 _ e) (by omega),
        end_move (2*m) (2*(m+1)) i (by omega)]
      ring
    rw [end_reproduces j (n-2*(m+1)) d (h.2 _ (by omega)) (by omega),
      end_move (n-2*(m+1)) n j (by omega)]
    ring

theorem corner_reproduces (h : KernelRange n c d) (odd : n%2 = 1) {i j : ℕ}
    (ij : i+j ≤ n) :
    cornerKernel n c d (tiltedTable c d i j) = endPt i * endPt (1+j) := by
  unfold cornerKernel
  rw [partial_telescope h (by omega) ij,end_reproduces i _ c (h.1 _ (by omega)) (by omega),
    end_move (2*(n/2)) 0 i (by omega),zero_add,end_move n 1 j odd]

end CellAverage
