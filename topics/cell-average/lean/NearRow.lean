import Reproduce
import MovingPoly

noncomputable section
namespace CellAverage

variable {n m : ℕ} {x y z : ℕ → ℝ} {a b c : ℝ}

theorem Near.recip (h : Near x a) (pa : 0 < a) :
    Near (fun i => 1 / x i) (1 / a) := by
  intro ε he
  obtain ⟨N,lo⟩ := h _ (half_pos pa)
  obtain ⟨M,hi⟩ := h _ (show 0 < ε*(a/2)*a from by positivity)
  refine ⟨max N M,fun i ih => ?_⟩
  have t : a/2 < x i := by linarith [(abs_lt.mp (lo i (by omega))).1]
  have p := (half_pos pa).trans t
  rw [div_sub_div 1 1 p.ne' pa.ne',one_mul,mul_one,abs_div,abs_of_pos (mul_pos p pa),
    div_lt_iff₀ (mul_pos p pa),abs_sub_comm]
  exact (hi i (by omega)).trans (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left t he) pa)

theorem near_tensor {F G : ℕ → RowFn} {f g : RowFn}
    (d : RowDegree n f) (df : ∀ i, RowDegree n (F i))
    (a : ∀ w, Near (fun i => F i w) (f w))
    (b : ∀ w, Near (fun i => G i w) (g w)) (w : Table) :
    Near (fun i => tensorRow (F i) (G i) w) (tensorRow f g w) :=
  near_apply d.rowX (fun i => (df i).rowX) (fun v => a (fun i => v i 0))
    (fun i j _ => G i (w j)) (fun j _ => g (w j)) (fun j _ => b (w j))

theorem near_tilted (h : Near x a) (j : ℕ) (w : ℕ → ℝ) :
    Near (fun i => tilted j (x i) w) (tilted j a w) :=
  (((Near.const 1).sub (h.mul (Near.const (capacity j)))).mul
    (Near.const (legendre j w))).add (h.mul (Near.const (legD j w)))

theorem near_end (h : Near x a) (s : a * capacity n < 1) (w : ℕ → ℝ) :
    Near (fun i => endKernel n (x i) w) (endKernel n a w) :=
  (((Near.const 1).sub (h.mul (Near.const (capacity n)))).recip (sub_pos.mpr s)).mul
    (Near.const (legD n w))

end CellAverage
