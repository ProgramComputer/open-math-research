import LegParity

noncomputable section
namespace CellAverage

theorem shift_integrate (i j : ℕ) :
    (j:ℝ) * moment (j-1+i) + (i:ℝ) * moment (j+(i-1)) = endPt (j+i+1) := by
  have e (k : ℕ) : (k:ℝ) * moment (k-1) = endPt (k+1) := by
    cases k with
    | zero => norm_num [endPt]
    | succ k =>
      rw [Nat.succ_sub_one, moment, show endPt (k.succ+1) = endPt k by
        unfold endPt; split_ifs <;> first | rfl | omega]
      push_cast
      field_simp
  rw [← e (j+i),Nat.cast_add,add_mul]
  congr 1
  · by_cases h : j=0
    · simp [h]
    rw [show j-1+i = j+i-1 by omega]
  · by_cases h : i=0
    · simp [h]
    rw [show j+(i-1) = j+i-1 by omega]

theorem raised_integral (n i j : ℕ) :
    raiseTerm n (fun a => moment (a+i)) j =
      (1 - ((i:ℝ)+2)/((n:ℝ)+1)) * moment (j+(i+1)) +
      ((i:ℝ)/((n:ℝ)+1)) * moment (j+(i-1)) := by
  have e := shift_integrate i j
  have t : ((j:ℝ)+i+2) * moment (j+i+1) = endPt (j+i+1) := by
    unfold moment
    push_cast
    rw [show (j:ℝ) + i + 1 + 1 = j + i + 2 by ring]
    field_simp
  unfold raiseTerm
  dsimp only
  rw [show j+1+i = j+i+1 by omega,show j+(i+1) = j+i+1 by omega]
  field_simp
  linarith only [e,t]

theorem leg_orth (n : ℕ) (i : ℕ) (hi : i < n) :
    legendre n (fun j => moment (j+i)) = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n
    · subst i
      refine Eq.trans (leg_parity _ _ (fun _ => 0) ?_) (leg_degree _).row.zeros
      intro j h
      simp [moment,endPt,show (j+n)%2 ≠ 0 by omega]
    change legendre n (raiseTerm n (fun j => moment (j+i))) = _
    rw [show raiseTerm n (fun j => moment (j+i)) =
      (fun j => (1 - ((i:ℝ)+2)/((n:ℝ)+1)) * moment (j+(i+1)) +
      ((i:ℝ)/((n:ℝ)+1)) * moment (j+(i-1))) from funext (raised_integral n i)]
    rw [(leg_degree n).row.add,(leg_degree n).row.scale,(leg_degree n).row.scale,
      ih (i-1) (by omega),mul_zero,add_zero]
    by_cases z : i+1=n
    · subst n
      push_cast
      field_simp
      ring
    rw [ih (i+1) (by omega),mul_zero]

end CellAverage
