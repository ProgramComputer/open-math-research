import NodeDet
import NearMoments

noncomputable section
namespace CellAverage
open Finset

variable {n : ℕ} {p : Poly} {P : ℕ → Poly} {x y a b : ℕ → ℝ} {s r u v : ℝ}

theorem Near.pow (hx : Near x s) (i : ℕ) :
    Near (fun j => x j ^ i) (s^i) := by
  induction i with
  | zero => simp only [pow_zero]; exact Near.const 1
  | succ i ih =>
    simp only [pow_succ]
    exact ih.mul hx

theorem Near.difference (hx : Near x s) {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : ∀ j, Near (fun i => A i j) (B j)) (j : ℕ) :
    Near (fun i => CellAverage.difference (x i) (A i) j) (CellAverage.difference s B j) := by
  induction j with
  | zero => exact Near.const 0
  | succ j ih => exact (h j).add (hx.mul ih)

/-- Pointwise convergence of polynomial functionals of bounded degree
suffices even when the table being tested varies with the index. -/
theorem near_apply (d : Degree n p) (h : ∀ i, Degree n (P i))
    (c : ∀ w : Table, Near (fun i => P i w) (p w)) (F : ℕ → Table) (f : Table)
    (t : ∀ j k, Near (fun i => F i j k) (f j k)) :
    Near (fun i => P i (F i)) (p f) := by
  have z := Near.triangle (k:=n) (fun i j k => coeff (P i) j k * F i j k)
    (fun j k => coeff p j k * f j k)
    (fun j k _ _ => (c (fun r s => entry j r * entry k s)).mul (t j k))
  change Near (fun i => build n (coeff (P i)) (F i)) (build n (coeff p) f) at z
  simp only [fun i => (h i).expand,d.expand] at z
  exact z

theorem near_val (d : Degree n p) (h : ∀ i, Degree n (P i))
    (c : ∀ w : Table, Near (fun i => P i w) (p w))
    (hx : Near x s) (hy : Near y r) :
    Near (fun i => val (P i) (x i) (y i)) (val p s r) :=
  near_apply d h c (fun i j k => x i ^ j * y i ^ k) _
    (fun j k => (hx.pow j).mul (hy.pow k))


theorem near_dx (d : Degree n p) (h : ∀ i, Degree n (P i))
    (c : ∀ w : Table, Near (fun i => P i w) (p w))
    (ha : Near a u) (hx : Near x s) (hy : Near y r) :
    Near (fun i => val (dx (a i) (P i)) (x i) (y i)) (val (dx u p) s r) := by
  apply near_apply d h c (fun i j k => difference (a i) (fun m => x i ^ m * y i ^ k) j)
    (fun j k => difference u (fun m => s^m * r^k) j)
  intro j k
  exact ha.difference (A:=fun i m => x i ^ m * y i ^ k)
    (B:=fun m => s^m * r^k) (fun m => (hx.pow m).mul (hy.pow k)) j

theorem near_dy (d : Degree n p) (h : ∀ i, Degree n (P i))
    (c : ∀ w : Table, Near (fun i => P i w) (p w))
    (ha : Near a u) (hb : Near b v) (hx : Near x s) (hy : Near y r) :
    Near (fun i => val (dy (a i) (b i) (P i)) (x i) (y i)) (val (dy u v p) s r) := by
  apply near_apply d h c
    (fun i j k => a i ^ j * difference (b i) (fun m => x i ^ 0 * y i ^ m) k)
    (fun j k => u^j * difference v (fun m => s^0 * r^m) k)
  intro j k
  exact (ha.pow j).mul (hb.difference (A:=fun i m => x i ^ 0 * y i ^ m)
    (B:=fun m => s^0 * r^m) (fun m => (hx.pow 0).mul (hy.pow m)) k)

end CellAverage
