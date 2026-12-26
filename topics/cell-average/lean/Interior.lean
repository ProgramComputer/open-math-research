import InteriorTest
import EvenSide
import OddSide
import VerticalResult
import Spatial

noncomputable section
namespace CellAverage

theorem no_horizontal {n : ℕ} (hn : 2 ≤ n) {u x y : ℝ} (lo : 0 < u) (hi : u < 1)
    (hx : |x| < 1) (hy : |y| = 1) : val (second n u) x y ≠ 0 := by
  let c := (1+u)*blockRate n u
  let d := (1-u)*blockRate n u
  have e := blockRate_positive n lo hi.le
  have a : 0 < d := mul_pos (sub_pos.mpr hi) e
  have b : d < c := mul_lt_mul_of_pos_right (by linarith only [lo]) e
  have h : c*capacity n < 1 := by
    have z : c*capacity n+d ≤ 1 := block_bound n lo hi.le
    linarith only [z,a]
  by_cases even : n%2 = 0
  · simpa only [second,aux,even,ite_true] using
      (even_side n hn even c d a b h).2.2 x y hx hy
  have g := odd_side n (by omega) c d a b h x y hx.le hy
  have t : 0 < val (oddAux n c d) x y := by linarith only [g]
  simpa only [second,aux,even,ite_false] using t.ne'

theorem via_interior : InteriorTest := by
  intro k hn h
  apply via_spatial k hn
  intro u lo hi q root unit s r xs yr zs zr
  have sx := (vertical (k/2) (by omega) u lo hi q root unit r yr).2.2 s xs zs
  have ry : |r| < 1 := yr.lt_of_ne (fun eq => no_horizontal hn lo hi sx eq zr)
  exact ⟨sx,ry,h u lo hi q root unit s r sx ry zs zr⟩

#print axioms via_interior
#print axioms even_side
#print axioms odd_side

end CellAverage
