import RowStart

/-!
No parity assumption on f is needed for the last moment. If μ is
symmetric, the polynomial X f(X) f(-X) is odd. Computing its integral
from the lower moments of f leaves only the leading coefficient of
f(-X) times the missing moment.
-/
noncomputable section
namespace CellAverage

variable {n : ℕ} {f : RowFn} {a : ℝ}

private def flipSign (i : ℕ) : ℝ := if i%2 = 0 then 1 else -1

private theorem side_skew (a : ℝ) (i j : ℕ) :
    flipSign i * sideMoment a (j+(i+1)) =
    (-1) * (flipSign j * sideMoment a (i+(j+1))) := by
  rw [show j+(i+1) = i+(j+1) by omega]
  by_cases e : (i+(j+1))%2 = 0
  · unfold flipSign
    split_ifs <;> first | omega | ring
  · simp [sideMoment,moment,endPt,e]

private theorem skew_zero (hf : Row f) (a : ℝ) :
    f (fun i => flipSign i * f (fun j => sideMoment a (j+(i+1)))) = 0 := by
  let w : Table := fun i j => flipSign i * sideMoment a (j+(i+1))
  have eq (i : ℕ) : f (fun j => w i j) =
      flipSign i * f (fun j => sideMoment a (j+(i+1))) := hf.scale _ _
  have tr (i : ℕ) : f (fun j => w j i) = (-1) * f (fun j => w i j) := by
    rw [← hf.scale]
    congr 1
    funext j
    exact side_skew _ _ _
  have e := hf.swap_apply hf w
  simp_rw [tr] at e
  rw [hf.scale] at e
  simp_rw [eq] at e
  linarith only [e]

theorem RowDegree.side_extra (hf : RowDegree n f) (lead : f (entry n) ≠ 0)
    (h : ∀ i ≤ n, f (fun j => sideMoment a (j+i)) = 0) :
    ∀ i ≤ n+1, f (fun j => sideMoment a (j+i)) = 0 := by
  intro i hi
  rcases lt_or_eq_of_le hi with lt|rfl
  · exact h i (by omega)
  let c := flipSign n * f (fun j => sideMoment a (j+(n+1)))
  have z := skew_zero hf.row a
  have e : f (fun j => c * entry n j) = 0 := by
    refine Eq.trans (hf.same_on _ _ ?_) z
    intro j hj
    rcases lt_or_eq_of_le hj with lt|rfl
    · simp [entry,lt.ne,h (j+1) lt]
    simp [entry,c]
  rw [hf.row.scale] at e
  have ne : flipSign n ≠ 0 := by unfold flipSign; split <;> norm_num
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right lead)).resolve_left ne

end CellAverage
