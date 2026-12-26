import AuxTest
import BlockBound

noncomputable section
namespace CellAverage

/-- Only the first parameter may reach the reciprocal capacity at
index n. All lower indices in the first parameter and all required
indices in the second have strictly positive denominators. -/
theorem block_range {n : ℕ} (hn : 0 < n) {u : ℝ} (lo : 0 < u) (hi : u ≤ 1) :
    KernelRange n ((1+u)*blockRate n u) ((1-u)*blockRate n u) := by
  let a := blockRate n u
  have pos : 0 < a := blockRate_positive n lo hi
  have c : 0 < (1+u)*a := by positivity
  have d : 0 ≤ (1-u)*a := mul_nonneg (sub_nonneg.mpr hi) pos.le
  have bound : (1+u)*a*capacity n ≤ 1 :=
    le_trans (le_add_of_nonneg_right d) (block_bound n lo hi)
  have increase (j : ℕ) (hj : j < n) : capacity j < capacity n := by
    have lt : (j:ℝ) < n := Nat.cast_lt.mpr hj
    have h : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have v : (0:ℝ) ≤ j := Nat.cast_nonneg j
    unfold capacity
    nlinarith only [lt,h,v,mul_pos (sub_pos.mpr lt) (add_pos_of_pos_of_nonneg h v)]
  constructor
  · intro j hj
    exact (mul_lt_mul_of_pos_left (increase j hj) c).trans_le bound
  intro j hj
  have mono : capacity j ≤ capacity n :=
    hj.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun h => (increase j h).le)
  have lt := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (show 1-u < 1+u by linarith only [lo]) pos) (capacity_pos n)
  exact (mul_le_mul_of_nonneg_left mono d).trans_lt (lt.trans_le bound)

end CellAverage
