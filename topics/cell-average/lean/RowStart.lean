import RowPair

/-! Enumerate the n by (n+1) Cartesian product in the order needed
by the starting condition of NodePath. -/
noncomputable section
namespace CellAverage

variable {n : ℕ} {x y : ℕ → ℝ} {f g v : RowFn} {a : ℝ}

theorem RowRoots.inj (h : RowRoots n f x) {i j : ℕ} (hi : i < n) (hj : j < n)
    (e : x i = x j) : i = j := by
  rcases lt_trichotomy i j with z|z|z
  · exact ((h.increasing i hi j hj z).ne e).elim
  · exact z
  · exact ((h.increasing j hj i hi z).ne e.symm).elim

theorem row_start (hn : 0 < n)
    (hf : RowDegree n f) (nf : f ≠ 0)
    (ort : ∀ i < n, f (fun j => lobattoMoment (j+i)) = 0)
    (side : ∀ i ≤ n, f (fun j => sideMoment a (j+i)) = 0)
    (hg : RowDegree (n+1) g) (ng : g ≠ 0)
    (gauss : ∀ i < n+1, g (fun j => moment (j+i)) = 0)
    (hv : RowDegree 1 v) :
    ∃ x y, GoodNodes n 1 a (rowXPoly f) (rowAux f g v) x y := by
  obtain ⟨x,hx⟩ := hf.lobatto_roots nf ort
  obtain ⟨y,hy⟩ := hg.gauss_roots ng gauss
  have left (i : ℕ) (hi : i < n*(n+1)) : i/(n+1) < n :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < n+1)).mpr hi
  have right (i : ℕ) : i%(n+1) < n+1 := Nat.mod_lt _ (by omega)
  refine ⟨fun i => x (i/(n+1)),fun i => y (i%(n+1)),?_,?_,?_,?_,?_,?_⟩
  · intro i hi j hj ne
    by_contra! e
    have d := hx.inj (left j hj) (left i hi) e.1
    have m := hy.inj (right j) (right i) e.2
    exact ne (by rw [← Nat.mod_add_div i (n+1),← d,← m,Nat.mod_add_div])
  · exact fun i hi => hx.inside _ (left i hi)
  · exact fun i _ => hy.inside _ (right i)
  · intro i hi
    rw [rowX_val]
    exact hx.zeros _ (left i hi)
  · intro i hi
    rw [rowAux_val hf hv (hx.zeros _ (left i hi))]
    exact hy.zeros _ (right i)
  · intro i hi
    have s := hx.zeros _ (left i hi)
    exact rowAux_signed hf hg hv s
      (hf.lobatto_sign hn nf side s (hx.inside _ (left i hi)))
      (hg.gauss_sign ng gauss (hy.zeros _ (right i)))

theorem via_row_start : RowStartTest := by
  intro n a f g v hn hf nf side hg ng gauss hv
  exact row_start hn hf nf (hf.row.lobatto_orthogonal side)
    (fun i hi => side i (by omega)) hg ng gauss hv

end CellAverage
