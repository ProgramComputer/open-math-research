import SpatialTest
import NearAux

noncomputable section
namespace CellAverage

theorem near_bend {n : ℕ} (hn : 2 ≤ n) {x y : ℕ → ℝ} {c d : ℝ}
    (hx : Near x c) (hy : Near y d) (h : KernelRange n c d) :
    Near (fun i => bend n (x i) (y i)) (bend n c d) := by
  have p : 0 < 1 - 6*d := by
    have k := h.2 2 hn
    norm_num [capacity] at k
    linarith only [k]
  have t : 0 < 1 - c := by
    have k := h.1 0 (by omega)
    norm_num [capacity] at k
    linarith only [k]
  have g : 0 < 2*(n:ℝ)-1 := by
    have v : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [v]
  have u := sub_pos.mpr (h.1 (n-2) (by omega))
  simp only [bend,div_eq_mul_inv]
  apply Near.mul
  · exact (((((Near.const 3).mul ((Near.const 1).sub (hx.mul (Near.const (capacity n))))).mul
      ((Near.const 1).sub hy)).mul ((Near.const 1).add hx)).mul
        (Near.const (n:ℝ))).mul (Near.const ((n:ℝ)-1))
  simp only [← one_div]
  apply Near.recip _ (by positivity)
  exact (((((Near.const 2).mul ((Near.const 1).sub ((Near.const 6).mul hy))).mul
    ((Near.const 1).sub hx)).mul (Near.const (2*(n:ℝ)+1))).mul
      (Near.const (2*(n:ℝ)-1))).mul ((Near.const 1).sub (hx.mul (Near.const (capacity (n-2)))))

end CellAverage
