import SideFactors

noncomputable section
namespace CellAverage

theorem sideWeight_first {m : ℕ} {c d : ℝ} (hm : 2 ≤ m)
    (hd : 0 < d) (dc : d ≤ c) (pc : c*capacity (2*m) < 1) :
    sideWeight (2*m) c d 1 < 1/(m:ℝ) := by
  have pd := (mul_le_mul_of_nonneg_right dc (capacity_pos _).le).trans_lt pc
  apply (sideWeight_factored (hd.trans_le dc) hd pc pd
    (show 0 < 1 by decide) (by omega)).trans_lt
  unfold capacity
  push_cast
  have t : (2:ℝ) ≤ m := by exact_mod_cast hm
  have p : 0 < (m:ℝ) := by linarith only [t]
  have e : 0 < 2*(m:ℝ)-2*1 := by linarith only [t]
  have h : 0 < (2*(2*(m:ℝ))-2*1+2)^2-1 := by nlinarith only [t]
  rw [div_lt_div_iff₀ (by positivity) p,← sub_pos]
  let w := (m:ℝ)-2
  have hw : 0 ≤ w := sub_nonneg.mpr t
  have z : 0 < 117 + 354*w + 305*w^2 + 94*w^3 + 8*w^4 := by positivity
  unfold w at z
  linarith only [z]

end CellAverage
