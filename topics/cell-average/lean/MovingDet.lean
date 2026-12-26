import MovingPoly
import PathTest

noncomputable section
namespace CellAverage

variable {m n : ℕ} {p q b : Poly} {P Q B : ℕ → Poly}
  {x y c d : ℕ → ℝ} {s r u a : ℝ}

/-- Convergence on all coefficient tests. -/
def TendsPoly (P : ℕ → Poly) (p : Poly) := ∀ w : Table, Near (fun i => P i w) (p w)

theorem TendsPoly.dx (h : TendsPoly P p) (dp : Degree n p) (dP : ∀ i, Degree n (P i))
    (hx : Near x s) : TendsPoly (fun i => CellAverage.dx (x i) (P i)) (CellAverage.dx s p) := by
  intro w
  apply near_apply dp dP h (fun i j k => difference (x i) (fun l => w l k) j)
    (fun j k => difference s (fun l => w l k) j)
  intro j k
  exact hx.difference (A:=fun _ l => w l k) (B:=fun l => w l k) (fun l => Near.const _) j

theorem TendsPoly.dy (h : TendsPoly P p) (dp : Degree n p) (dP : ∀ i, Degree n (P i))
    (hx : Near x s) (hy : Near y r) :
    TendsPoly (fun i => CellAverage.dy (x i) (y i) (P i)) (CellAverage.dy s r p) := by
  intro w
  apply near_apply dp dP h (fun i j k => x i ^ j * difference (y i) (fun l => w 0 l) k)
    (fun j k => s^j * difference r (fun l => w 0 l) k)
  intro j k
  exact (hx.pow j).mul (hy.difference (A:=fun _ l => w 0 l) (B:=fun l => w 0 l)
    (fun l => Near.const _) k)

theorem TendsPoly.prod (h : TendsPoly P p) (dp : Degree n p) (dP : ∀ i, Degree n (P i))
    (g : TendsPoly Q q) :
    TendsPoly (fun i => product (P i) (Q i)) (product p q) := by
  intro w
  exact near_apply dp dP h
    (fun i j k => Q i (fun r s => w (j+r) (k+s)))
    (fun j k => q (fun r s => w (j+r) (k+s))) (fun j k => g _)

theorem TendsPoly.cost (h : TendsPoly P p) (hc : Near c u) (hd : Near d a) :
    Near (fun i => residual (c i) (d i) (P i)) (residual u a p) :=
  (h _).sub (hd.mul ((((Near.const 1).add hc).mul (h _)).add (((Near.const 1).sub hc).mul (h _))))

theorem det_tends (dq : Degree n q) (dQ : ∀ i, Degree n (Q i))
    (db : Degree m b) (dB : ∀ i, Degree m (B i))
    (cq : TendsPoly Q q) (cb : TendsPoly B b) (hx : Near x s) (hy : Near y r) :
    TendsPoly (fun i => detPoly (Q i) (B i) (x i) (y i)) (detPoly q b s r) := by
  intro w
  exact ((cq.dx dq dQ hx).prod (dq.dx _) (fun i => (dQ i).dx _) (cb.dy db dB hx hy) w).sub
    ((cb.dx db dB hx).prod (db.dx _) (fun i => (dB i).dx _) (cq.dy dq dQ hx hy) w)

end CellAverage
