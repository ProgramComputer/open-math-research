import SpatialTest
import RowTrace

noncomputable section
namespace CellAverage

variable {n : ℕ} {c d : ℝ}

theorem shrink_capacity (hn : 2 ≤ n) :
    6 ≤ capacity n ∧ capacity (n-2) < capacity n := by
  have v : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold capacity
  rw [Nat.cast_sub hn]
  norm_num
  constructor <;> nlinarith

theorem bend_compare (hn : 2 ≤ n) (hc : 0 < c) (h : c*capacity n < 1) (hi : d < c) :
    (1-c)*(1-c*capacity n) ≤ (1-6*d)*(1-c*capacity (n-2)) := by
  have z := sub_pos.mpr ((mul_lt_mul_of_pos_left (shrink_capacity hn).2 hc).trans h)
  have a : (2:ℝ) ≤ n := by exact_mod_cast hn
  have e : (1-6*d)*(1-c*capacity (n-2)) - (1-c)*(1-c*capacity n) =
      6*(c-d)*(1-c*capacity (n-2))+2*c*((n:ℝ)-2)+
        c^2*((n:ℝ)-2)*(5*(n:ℝ)+1)/2 := by
    unfold capacity
    rw [Nat.cast_sub hn]
    push_cast
    ring
  apply sub_nonneg.mp
  rw [e]
  have k := sub_nonneg.mpr a
  have l := sub_pos.mpr hi
  positivity

theorem bend_factor {r : ℝ} (hr : 2 ≤ r) (hc : 0 < c) (h6 : 6*c < 1) :
    3*(1+c)*r*(r-1) < 2*(1-c)^2*((2*r+1)*(2*r-1)) := by
  have h : 3*(1+c) < 8*(1-c)^2 := by nlinarith
  have t : 4*(r*(r-1)) < (2*r+1)*(2*r-1) := by linarith
  have p : 0 < r*(r-1) := by have := sub_pos.mpr (show 1<r by linarith);positivity
  linarith only [mul_lt_mul_of_pos_right h p,
    mul_le_mul_of_nonneg_left t.le (sq_nonneg (1-c))]

end CellAverage
