import SidesTest
import QIncrement

/-! At the last index the lower capacity is zero. Its polynomial
formula holds also at x degree 0 or 1, so both parities give the
same numerator in the difference of successive kernel values. -/
noncomputable section
namespace CellAverage
variable {n j : ℕ} {c d : ℝ}

def sidePrev (n j : ℕ) : ℝ :=
  if j = n/2 then 0 else capacity (n-2*j-2)

theorem sidePrev_nonneg (n j : ℕ) : 0 ≤ sidePrev n j := by
  unfold sidePrev
  split
  · exact le_rfl
  exact (capacity_pos _).le

theorem sidePrev_cast (h : 2*j ≤ n) :
    sidePrev n j = ((n:ℝ)-2*j-1)*((n:ℝ)-2*j)/2 := by
  unfold sidePrev
  split
  · rename_i e
    rcases (show n = 2*j ∨ n = 2*j+1 by omega) with eq|eq <;> rw [eq] <;> push_cast <;> ring
  have g : 2 ≤ n-2*j := by omega
  unfold capacity
  rw [Nat.cast_sub g,Nat.cast_sub h]
  push_cast
  ring

theorem sidePrev_gap (h : 2*j ≤ n) :
    capacity (n-2*j) - sidePrev n j = 2*((n:ℝ)-2*j)+1 := by
  rw [sidePrev_cast h,capacity,Nat.cast_sub h]
  push_cast
  ring

theorem sidePrev_lt (h : 2*j ≤ n) : sidePrev n j < capacity (n-2*j) := by
  apply sub_pos.mp
  rw [sidePrev_gap h]
  have t : 2*(j:ℝ) ≤ n := by exact_mod_cast h
  linarith only [t]

theorem sideWeight_fraction (hc : 0 < c) (pc : c*capacity n < 1) (h : 2*j ≤ n) (d : ℝ) :
    sideWeight n c d j =
      c*d*capacity (2*j)*(capacity (n-2*j)-sidePrev n j) /
        ((1-d*capacity (2*j))*(1-c*capacity (n-2*j))*(1-c*sidePrev n j)) := by
  have x := q_pole hc pc (show n-2*j ≤ n by omega)
  have z : 0 < 1-c*sidePrev n j :=
    x.trans (sub_lt_sub_left (mul_lt_mul_of_pos_left (sidePrev_lt h) hc) _)
  have t : (if j = n/2 then 0 else kernelValue (n-2*j-2) c) =
      sidePrev n j / (1-c*sidePrev n j) := by
    unfold sidePrev kernelValue
    split <;> simp
  rw [sideWeight,t,kernelValue,kernelValue,div_sub_div _ _ x.ne' z.ne']
  rw [show capacity (n-2*j)*(1-c*sidePrev n j)-(1-c*capacity (n-2*j))*sidePrev n j =
      capacity (n-2*j)-sidePrev n j by ring]
  rw [← mul_div_assoc (c*d),div_mul_div_comm,← mul_assoc]

theorem sideWeight_pos (hc : 0 < c) (hd : 0 < d)
    (pc : c*capacity n < 1) (pd : d*capacity n < 1) (h : 2*j ≤ n) :
    0 < sideWeight n c d j := by
  have y := q_pole hd pd h
  have x := q_pole hc pc (show n-2*j ≤ n by omega)
  have z : 0 < 1-c*sidePrev n j :=
    x.trans (sub_lt_sub_left (mul_lt_mul_of_pos_left (sidePrev_lt h) hc) _)
  rw [sideWeight_fraction hc pc h d]
  exact div_pos (mul_pos (mul_pos (mul_pos hc hd) (capacity_pos _)) (sub_pos.mpr (sidePrev_lt h)))
    (mul_pos (mul_pos y x) z)

end CellAverage
