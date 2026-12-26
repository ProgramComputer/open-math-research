import QKernelTest
import Reproduce

/-!
The last even layer can use the kernel of index n at positive
unequal weights. At that layer the other factor is constant.
-/
noncomputable section
namespace CellAverage
variable {m n i j : ℕ} {c d : ℝ}

theorem qKernel_degree (n : ℕ) (c d : ℝ) : Degree n (qKernel n c d) :=
  (rows_degree d c (n:=n) (m:=n/2) (by omega)).swap

theorem final_telescope (h : KernelRange n c d) (hc : c*capacity n < 1)
    (hm : 2*m ≤ n) (ij : i+j ≤ n) :
    rowsTo n c d m (tiltedTable c d i j) = endKernel (2*m) c (tiltShift c i) * endPt (n+j) := by
  rcases hm.eq_or_lt with eq|lt
  · have t (a b : ℕ) : tensorRow (endKernel a c) (endKernel b d) (tiltedTable c d i j) =
        endKernel a c (tiltShift c i)*endKernel b d (tiltShift d j) :=
      tensor_value (end_degree _ _).row (end_degree _ _).row _ _
    cases m with
    | zero => simp only [rowsTo,t,mul_zero,end_reproduces j n d (h.2 _ le_rfl) (by omega)]
    | succ m =>
      simp only [rowsTo,partial_telescope (m:=m) h (by omega) ij,t]
      by_cases s : i < n
      · rw [end_reproduces i (2*m) c (h.1 _ (by omega)) (by omega),
          end_reproduces i (2*(m+1)) c (eq.symm ▸ hc) (by omega),
          end_move (2*m) (2*(m+1)) i (by omega)]
        ring
      rw [end_reproduces j (n-2*(m+1)) d (h.2 _ (by omega)) (by omega),
        end_move (n-2*(m+1)) n j (by omega)]
      ring
  exact partial_telescope h lt ij

theorem qKernel_reproduces (h : KernelRange n d c) (hd : d*capacity n < 1)
    (ij : i+j ≤ n) :
    qKernel n c d (tiltedTable c d i j) = endPt (n+i) * endPt j := by
  have e : (fun r s => tiltedTable c d i j s r) = tiltedTable d c j i :=
    by funext r s; exact mul_comm _ _
  have t : d * capacity (2*(n/2)) < 1 := by
    rcases (show 2*(n/2) ≤ n by omega).eq_or_lt with eq|lt
    · rw [eq]; exact hd
    exact h.1 _ lt
  unfold qKernel swap cornerKernel
  rw [e,final_telescope h hd (by omega) (by omega),
    end_reproduces j (2*(n/2)) d t (by omega),
    end_move (2*(n/2)) 0 j (by omega),zero_add,mul_comm]

end CellAverage
