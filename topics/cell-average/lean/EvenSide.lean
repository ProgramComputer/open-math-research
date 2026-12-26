import EvenSideTest
import BendUnit
import EdgeValue
import TiltedStrict

noncomputable section
namespace CellAverage

theorem even_side : EvenSideTest := by
  intro n hn even c d hd hi h
  obtain ⟨a,b⟩ := bend_unit hn hd hi h
  refine ⟨a,b,?_⟩
  intro x y hx hy
  rw [even_value c d _ x hy even]
  apply mul_ne_zero
  · intro e
    rw [e,abs_zero] at hy
    exact zero_ne_one hy
  have p := hd.trans hi
  have u := tilted_strict (by omega : 0<n) even p.le h hx
  have v : rowVal (tilted (n-2) c) x ≤ 1 := by
    by_cases z : n-2=0
    · rw [z,tilted_zero_index]
      simp [rowVal,rowUnit]
    have w := (mul_lt_mul_of_pos_left (shrink_capacity hn).2 p).trans h
    exact (tilted_strict (by omega) (by omega) p.le w hx).le
  have g := mul_lt_mul_of_pos_left u (sub_pos.mpr b)
  have r := mul_le_mul_of_nonneg_left v a
  exact ne_of_gt (by linarith only [g,r])

#print axioms even_side

end CellAverage
