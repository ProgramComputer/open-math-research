import QKernelTest
import RowTrace

/-!
The difference of two successive even endpoint kernels has a fixed
positive numerator. This makes its monotonicity visible term by term.
-/
noncomputable section
namespace CellAverage

variable {n i : ℕ} {a b : ℝ}

theorem q_pole (hb : 0 < b) (p : b*capacity n < 1) (e : i ≤ n) :
    0 < 1 - b*capacity i := by
  have le : capacity i ≤ capacity n := by
    clear p
    induction n, e using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ h => exact h.trans (capacity_step k)
  exact sub_pos.mpr ((mul_le_mul_of_nonneg_left le hb.le).trans_lt p)

theorem kernelValue_mono (e : a ≤ b) (hi : 0 < 1 - b*capacity i) :
    0 ≤ kernelValue i a ∧ kernelValue i a ≤ kernelValue i b := by
  have le := sub_le_sub_left (mul_le_mul_of_nonneg_right e (capacity_pos i).le) 1
  exact ⟨(div_pos (capacity_pos i) (hi.trans_le le)).le,
    div_le_div_of_nonneg_left (capacity_pos i).le hi le⟩

theorem evenIncrement_fraction
    (lo : 0 < 1 - a*capacity (2*i)) (hi : 0 < 1 - a*capacity (2*(i+1))) :
    evenIncrement a (i+1) = (4*((i:ℝ)+1)+1) /
      ((1-a*capacity (2*(i+1)))*(1-a*capacity (2*i))) := by
  rw [evenIncrement,kernelValue,kernelValue,div_sub_div _ _ hi.ne' lo.ne']
  congr 1
  unfold capacity
  push_cast
  ring

theorem evenIncrement_mono (e : a ≤ b) (hb : 0 < b) (p : b*capacity n < 1)
    (hi : 2*i ≤ n) :
    0 ≤ evenIncrement a i ∧ evenIncrement a i ≤ evenIncrement b i := by
  cases i with
  | zero => exact kernelValue_mono e (q_pole hb p (by omega))
  | succ i =>
    have le (j : ℕ) : 1-b*capacity j ≤ 1-a*capacity j :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right e (capacity_pos j).le) _
    have x := q_pole hb p hi
    have y := q_pole hb p (show 2*i ≤ n by omega)
    have v := x.trans_le (le _)
    have w := y.trans_le (le _)
    rw [evenIncrement_fraction w v,evenIncrement_fraction y x]
    exact ⟨by positivity, div_le_div_of_nonneg_left (by positivity) (mul_pos x y)
      (mul_le_mul (le _) (le _) y.le v.le)⟩

end CellAverage
