import SelectNodes

noncomputable section
namespace CellAverage
namespace NodePath

variable {n : ℕ} {u : ℝ} {v : ℕ → ℝ} {X Y : ℕ → ℕ → ℝ} {x y : ℕ → ℝ}
  {g : NodePath n}

/-- Before the final weight a limit of a positive rule still has positive
determinant ratios. Bound the weights before taking limits, when the
nodes are known to be distinct. -/
theorem close_node (lo : 0 < u) (hi : u < 1) (iv : interiorSeq v) (hv : Near v u)
    (data : ∀ i, GoodNodes n (v i) (g.a (v i)) (g.q (v i)) (g.b (v i)) (X i) (Y i))
    {j : ℕ} (hj : j < n*(n+1))
    (hx : Near (fun i => X i j) (x j)) (hy : Near (fun i => Y i j) (y j)) :
    |x j| < 1 ∧ |y j| < 1 ∧ val (g.q u) (x j) (y j) = 0 ∧
    val (g.b u) (x j) (y j) = 0 ∧
    0 < signedJac u (g.a u) (g.q u) (g.b u) (x j) (y j) := by
  have dq := g.degreeQ u lo hi.le
  have db := g.degreeB u lo hi.le
  have dQ := g.seq_degQ iv
  have dB := g.seq_degB iv
  have cq := g.tends_q lo hi.le iv hv
  have cb := g.tends_b lo hi.le iv hv
  have hu := g.rate u lo hi.le v iv hv
  have xlim := hx.norm.le (Near.const 1) (fun i => ((data i).xCell j hj).le)
  have ylim := hy.norm.le (Near.const 1) (fun i => ((data i).yCell j hj).le)
  have qz := (near_val dq dQ cq hx hy).eq_zero (fun i => (data i).zerosQ j hj)
  have bz := (near_val db dB cb hx hy).eq_zero (fun i => (data i).zerosB j hj)
  obtain ⟨xc,yc,nz⟩ := g.exclude _ lo hi _ _ xlim ylim qz bz
  have T := (det_tends dq dQ db dB cq cb hx hy).cost hv hu
  have J := jac_tends dq dQ db dB cq cb hx hy
  have bounded := T.norm.le J.norm (fun i =>
    (g.data (iv i).1 (iv i).2 (data i)).weight_bound
      (g.nonnegative _ (iv i).1 (iv i).2) hj)
  have jnz := (abs_pos.mp ((abs_pos.mpr nz).trans_le bounded))
  have nonneg := (J.mul T).nonneg (fun i => ((data i).signs j hj).le)
  exact ⟨xc,yc,qz,bz,lt_of_le_of_ne nonneg (mul_ne_zero jnz nz).symm⟩

end NodePath
end CellAverage
