import QIncrement
import QKernel
import QRateTest

/-! Comparing scalar sums below the first pole gives uniqueness
of the positive optimizing rate. -/
noncomputable section
namespace CellAverage
open Finset
variable {n : ℕ} {u a b c d x y : ℝ}

theorem qSecular_mono (cx : c ≤ x) (dy : d ≤ y) (hx : 0 < x) (hy : 0 < y)
    (px : x * capacity n < 1) (py : y * capacity n < 1) :
    qSecular n c d ≤ qSecular n x y := by
  apply sum_le_sum
  intro i hi
  have lt := mem_range.mp hi
  obtain ⟨p,r⟩ := evenIncrement_mono dy hy py (show 2*i ≤ n by omega)
  obtain ⟨q,s⟩ := kernelValue_mono cx (q_pole hx px (show n-2*i ≤ n by omega))
  exact mul_le_mul r s q (p.trans r)

/-- Any larger positive rate still below the first pole has scalar
left side strictly greater than one. -/
theorem qSecular_above (lo : 0 < u) (hi : u < 1) (ha : 0 < a) (lt : a < b)
    (p : (1+u)*b*capacity n < 1)
    (h : (1+u)*a*((1-u)*a)*qSecular n ((1+u)*a) ((1-u)*a) = 1) :
    1 < (1+u)*b*((1-u)*b)*qSecular n ((1+u)*b) ((1-u)*b) := by
  have l : 0 < 1+u := by positivity
  have r : 0 < 1-u := sub_pos.mpr hi
  have hb := ha.trans lt
  have e := mul_lt_mul_of_pos_left lt l
  have f := mul_lt_mul_of_pos_left lt r
  have g := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (show 1-u < 1+u by linarith only [lo]) hb) (capacity_pos n)
  have inc := qSecular_mono e.le f.le (mul_pos l hb) (mul_pos r hb) p (g.trans p)
  have pos : 0 < qSecular n ((1+u)*a) ((1-u)*a) := by
    apply pos_of_mul_pos_right _ (mul_pos (mul_pos l ha) (mul_pos r ha)).le
    rw [h]
    exact zero_lt_one
  apply lt_of_eq_of_lt h.symm
  exact (mul_lt_mul_of_pos_right (mul_lt_mul e f.le (mul_pos r ha) (mul_pos l hb).le) pos).trans_le
    (mul_le_mul_of_nonneg_left inc (mul_pos (mul_pos l hb) (mul_pos r hb)).le)

theorem via_q_rate : QRateTest := by
  intro n hn u lo hi a
  dsimp only
  have e := (via_q_kernel n hn u lo hi).1
  have p := (block_strict n lo hi).1
  have h := blockRate_positive n lo hi.le
  constructor
  · rintro rfl
    exact ⟨h,p,e⟩
  rintro ⟨ha,pa,ea⟩
  rcases lt_trichotomy a (blockRate n u) with lt|eq|gt
  · exact ((qSecular_above lo hi ha lt p ea).ne e.symm).elim
  · exact eq
  exact ((qSecular_above lo hi h gt pa e).ne ea.symm).elim

#print axioms via_q_rate
end CellAverage
