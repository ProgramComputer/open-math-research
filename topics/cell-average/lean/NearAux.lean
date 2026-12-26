import NearRow
import EvenAux

noncomputable section
namespace CellAverage

variable {n m : ℕ} {x y z : ℕ → ℝ} {a b c : ℝ}

theorem near_K_pair (hx : Near x a) (hy : Near y b) (u : a*capacity n < 1)
    (v : b*capacity m < 1) (w : Table) :
    Near (fun i => tensorRow (endKernel n (x i)) (endKernel m (y i)) w)
      (tensorRow (endKernel n a) (endKernel m b) w) :=
  near_tensor (end_degree _ _) (fun _ => end_degree _ _) (near_end hx u) (near_end hy v) w

theorem near_rows (hx : Near x a) (hy : Near y b) (h : KernelRange n a b)
    (e : 2*m < n) (w : Table) :
    Near (fun i => rowsTo n (x i) (y i) m w) (rowsTo n a b m w) := by
  induction m with
  | zero =>
    exact near_K_pair hx hy (h.1 0 (by omega)) (h.2 n le_rfl) w
  | succ m ih =>
    have t := h.2 (n-2*(m+1)) (by omega)
    exact ((ih (by omega)).add (near_K_pair hx hy (h.1 _ e) t w)).sub
      (near_K_pair hx hy (h.1 (2*m) (by omega)) t w)

theorem near_odd (hx : Near x a) (hy : Near y b) (h : KernelRange n a b)
    (odd : n%2 = 1) (w : Table) :
    Near (fun i => oddAux n (x i) (y i) w) (oddAux n a b w) := by
  have t := near_rows (m:=n/2) hx hy h (by omega)
  have v := t (fun i j => (1:ℝ)^i*1^j)
  exact (((Near.const 1).sub ((hx.mul hy).mul v)).mul
    (near_tilted hy (n+1) (fun i => w 0 i))).add
      ((hx.mul hy).mul (t (fun i j => w i (j+1))))

theorem near_even (n : ℕ) (hx : Near x a) (hy : Near y b) (hz : Near z c) (w : Table) :
    Near (fun i => evenAux n (x i) (y i) (z i) w) (evenAux n a b c w) := by
  have r := near_tilted hy (n+1) (fun i => w 0 i)
  have t := near_tensor (G:=fun _ => rowVar) (g:=rowVar) (tilted_degree n a)
    (fun i => tilted_degree n (x i)) (near_tilted hx n) (fun _ => Near.const _) w
  have q := near_tensor (tilted_degree (n-2) a) (fun i => tilted_degree (n-2) (x i))
    (near_tilted hx _) (near_tilted hy 3) w
  exact (r.sub (((Near.const 1).sub hz).mul t)).sub (hz.mul q)

theorem near_aux (hx : Near x a) (hy : Near y b) (hz : Near z c)
    (h : KernelRange n a b) (w : Table) :
    Near (fun i => aux n (x i) (y i) (z i) w) (aux n a b c w) := by
  by_cases e : n%2 = 0
  · simp only [aux,e,ite_true]
    exact near_even n hx hy hz w
  simp only [aux,e,ite_false]
  exact near_odd hx hy h (by omega) w

end CellAverage
