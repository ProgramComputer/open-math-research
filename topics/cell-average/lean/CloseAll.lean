import CloseNode

noncomputable section
namespace CellAverage
namespace NodePath

variable {n : ℕ} {u : ℝ} {v : ℕ → ℝ} {X Y : ℕ → ℕ → ℝ} {x y : ℕ → ℝ}
  {g : NodePath n}

/-- At different labeled nodes the divided-difference determinant
vanishes. A collision would therefore force the limiting Jacobian to
vanish, contradicting the sign obtained from the bound on the weights. -/
theorem close_nodes (lo : 0 < u) (hi : u < 1) (iv : interiorSeq v) (hv : Near v u)
    (data : ∀ i, GoodNodes n (v i) (g.a (v i)) (g.q (v i)) (g.b (v i)) (X i) (Y i))
    (lim : ∀ j < n*(n+1), Near (fun i => X i j) (x j) ∧ Near (fun i => Y i j) (y j)) :
    GoodNodes n u (g.a u) (g.q u) (g.b u) x y := by
  have pt (j : ℕ) (hj : j < n*(n+1)) :=
    close_node (x:=x) (y:=y) lo hi iv hv data hj (lim j hj).1 (lim j hj).2
  refine ⟨?_,fun j hj => (pt j hj).1,fun j hj => (pt j hj).2.1,
    fun j hj => (pt j hj).2.2.1,fun j hj => (pt j hj).2.2.2.1,fun j hj => (pt j hj).2.2.2.2⟩
  intro j hj k hk ne
  by_contra! e
  have dq := g.degreeQ u lo hi.le
  have db := g.degreeB u lo hi.le
  have dQ := g.seq_degQ iv
  have dB := g.seq_degB iv
  have cq := g.tends_q lo hi.le iv hv
  have cb := g.tends_b lo hi.le iv hv
  have td := det_tends dq dQ db dB cq cb (lim j hj).1 (lim j hj).2
  have z := near_val (det_degree dq db (x j) (y j))
    (fun i => det_degree (dQ i) (dB i) (X i j) (Y i j)) td (lim k hk).1 (lim k hk).2
  have eq := z.eq_zero (fun i => det_vanish (dQ i) (dB i) ((data i).zerosQ _ hj)
    ((data i).zerosB _ hj) ((data i).zerosQ _ hk) ((data i).zerosB _ hk)
    ((data i).distinct _ hj _ hk ne))
  rw [e.1,e.2,det_self dq db] at eq
  have sign := (pt j hj).2.2.2.2
  rw [signedJac,eq,zero_mul] at sign
  exact lt_irrefl _ sign

theorem closed (lo : 0 < u) (hi : u < 1) (iv : interiorSeq v) (hv : Near v u)
    (h : ∀ i, g.good (v i)) : g.good u := by
  unfold good at h
  choose X Y data using h
  obtain ⟨σ,x,y,b,lim⟩ := select_nodes (fun i => (data i).xCell) (fun i => (data i).yCell)
  exact ⟨x,y,close_nodes lo hi (v:=fun i => v (σ i)) (X:=fun i => X (σ i))
    (Y:=fun i => Y (σ i)) (fun i => iv _) (hv.comp b) (fun i => data _) lim⟩

end NodePath
end CellAverage
