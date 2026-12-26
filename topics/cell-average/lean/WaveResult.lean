import WaveBound
import WaveLimit

noncomputable section
namespace CellAverage

theorem wave_abs {l : ℕ} (even : l%2 = 0) (y : ℝ) :
    rowVal (legD l) y = rowVal (legD l) |y| := by
  unfold rowVal legD
  apply leg_parity
  intro i hi
  have e : Even (i-1) := Nat.even_iff.mpr (by omega)
  simp [e.pow_abs]

theorem second_wave (y : ℝ) : -(1:ℝ)/4 ≤ rowVal (legD 2) y / capacity 2 := by
  have eq : rowVal (legD 2) y / capacity 2 = (5*y^2-1)/4 := by
    norm_num [rowVal,legD,legendre,raiseTerm,capacity]
    ring
  rw [eq]
  nlinarith [sq_nonneg y]

theorem fourth_wave (y : ℝ) : -(1:ℝ)/6 ≤ rowVal (legD 4) y / capacity 4 := by
  have eq : rowVal (legD 4) y / capacity 4 + 1/6 = 7*(3*y^2-1)^2/24 := by
    norm_num [rowVal,legD,legendre,raiseTerm,capacity]
    ring
  linarith only [eq,sq_nonneg (3*y^2-1)]

theorem wave_bound : WaveBound := by
  intro l p even y h
  split
  · rename_i e
    subst l
    exact second_wave y
  by_cases a : l=4
  · subst l
    exact fourth_wave y
  rw [wave_abs even]
  exact wave_nonnegative_arg (by omega) (abs_nonneg y) h

#print axioms wave_bound

end CellAverage
