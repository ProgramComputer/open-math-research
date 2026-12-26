import VSum
import SideEnd

noncomputable section
namespace CellAverage
open Finset

theorem vOddWeight {m : ℕ} {c d : ℝ} (hm : 0 < m)
    (hc : 0 < c) (hd : 0 < d) (pc : c*capacity (2*m-1) < 1)
    (pd : d*capacity (2*m-1) < 1)
    (total : (∑ j ∈ range (m-1+1), sideWeight (2*m-1) c d j) = 1) :
    1/4 < sideWeight (2*m-1) c d 0 := by
  have s := (via_v_sum _ _ _ hc hd pc pd m hm).2 rfl
  rw [sum_range_succ'] at total
  linarith only [total,s]

private theorem vEnds {m : ℕ} {w : ℕ → ℝ} (hm : 0 < m)
    (total : (∑ j ∈ range (m+1), w j) = 1) :
    (∑ j ∈ range (m-1), w (j+1)) + w 0 + w m = 1 := by
  rw [← sum_range_succ',Nat.sub_add_cancel hm,← sum_range_succ]
  exact total

/-- The first and last terms of even degree are both exceptional.
The two endpoint errors use exactly the 11/(28m) saved by telescoping. -/
theorem vEvenWeight {m : ℕ} {c d : ℝ} (hm : 0 < m)
    (hd : 0 < d) (dc : d ≤ c) (pc : c*capacity (2*m) < 1)
    (total : (∑ j ∈ range (m+1), sideWeight (2*m) c d j) = 1) :
    0 < sideWeight (2*m) c d 0 - (1-sideWeight (2*m) c d 0)/6 -
      sideWeight (2*m) c d 1/12 := by
  obtain ⟨last,first⟩ := via_side_end m hm c d hd dc pc
  have ends := vEnds hm total
  by_cases h : m = 1
  · subst m
    norm_num at ends last
    linarith only [ends,last]
  have pd := (mul_le_mul_of_nonneg_right dc (capacity_pos _).le).trans_lt pc
  have s := (via_v_sum _ _ _ (hd.trans_le dc) hd pc pd m hm).1 rfl
  have f := first (by omega)
  have p : 0 < (m:ℝ) := by exact_mod_cast hm
  have z : (20*(m:ℝ)-11)/(28*m) + 1/(4*(m:ℝ)) + 1/(m:ℝ)/7 = 5/7 := by
    field_simp
    ring
  linarith only [ends,s,f,last,z]

end CellAverage
