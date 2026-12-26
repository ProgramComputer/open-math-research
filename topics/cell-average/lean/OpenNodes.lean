import SelectNodes
import LocalNode

noncomputable section
namespace CellAverage
namespace NodePath

variable {n : ℕ} {u : ℝ} {v : ℕ → ℝ} {x y : ℕ → ℝ} {g : NodePath n}

/-- The local existence theorem gives a limit statement for one
label. The strict inequalities can all be imposed on the same tail. -/
theorem open_node (lo : 0 < u) (hi : u ≤ 1) (iv : interiorSeq v) (hv : Near v u)
    (data : GoodNodes n u (g.a u) (g.q u) (g.b u) x y)
    (j : ℕ) (hj : j < n*(n+1)) :
    ∃ a b : ℕ → ℝ, Near a (x j) ∧ Near b (y j) ∧ After (fun i =>
      |a i| < 1 ∧ |b i| < 1 ∧ 0 < signedJac (v i) (g.a (v i)) (g.q (v i)) (g.b (v i)) (a i) (b i) ∧
      val (g.q (v i)) (a i) (b i) = 0 ∧ val (g.b (v i)) (a i) (b i) = 0) := by
  have dq := g.degreeQ u lo hi
  have db := g.degreeB u lo hi
  have dQ := g.seq_degQ iv
  have dB := g.seq_degB iv
  have cq := g.tends_q lo hi iv hv
  have cb := g.tends_b lo hi iv hv
  have hu := g.rate u lo hi v iv hv
  obtain ⟨a,b,ha,hb,z⟩ := local_node dq db dQ dB cq cb (data.xCell j hj)
    (data.yCell j hj) (data.zerosQ j hj) (data.zerosB j hj) (data.simple j hj)
  have s := signed_tends dq dQ db dB cq cb ha hb hv hu
  exact ⟨a,b,ha,hb,(ha.norm.after_lt (Near.const 1) (data.xCell j hj)).and
    ((hb.norm.after_lt (Near.const 1) (data.yCell j hj)).and
    (((Near.const 0).after_lt s (data.signs j hj)).and z))⟩


theorem propagates (lo : 0 < u) (hi : u ≤ 1) (iv : interiorSeq v) (hv : Near v u)
    (h : g.good u) : After (fun i => g.good (v i)) := by
  classical
  obtain ⟨x,y,data⟩ := h
  let m := n*(n+1)
  let test (a b : ℕ → ℝ) (i : ℕ) := |a i| < 1 ∧ |b i| < 1 ∧
    0 < signedJac (v i) (g.a (v i)) (g.q (v i)) (g.b (v i)) (a i) (b i) ∧
    val (g.q (v i)) (a i) (b i) = 0 ∧ val (g.b (v i)) (a i) (b i) = 0
  have exists_all (j : ℕ) : ∃ a b : ℕ → ℝ, j < m →
      Near a (x j) ∧ Near b (y j) ∧ After (test a b) := by
    by_cases hj : j < m
    · obtain ⟨a,b,z⟩ := open_node lo hi iv hv data j hj
      exact ⟨a,b,fun _ => z⟩
    exact ⟨0,0,fun e => (hj e).elim⟩
  choose a b E using exists_all
  have each := after_all m (fun i j => test (a j) (b j) i) (fun j hj => (E j hj).2.2)
  have pairs : After (fun i => ∀ j < m, ∀ k < m, j ≠ k → a k i ≠ a j i ∨ b k i ≠ b j i) := by
    apply after_all m
    intro j hj
    apply after_all m
    intro k hk
    by_cases e : j = k
    · exact ⟨0,fun _ _ ne => (ne e).elim⟩
    rcases data.distinct j hj k hk e with t | t
    · exact ((E k hk).1.after_ne (E j hj).1 t).mp (fun _ ne _ => Or.inl ne)
    exact ((E k hk).2.1.after_ne (E j hj).2.1 t).mp (fun _ ne _ => Or.inr ne)

  apply (pairs.and each).mp
  intro i f
  exact ⟨fun j => a j i,fun j => b j i,f.1,fun j hj => (f.2 j hj).1,
    fun j hj => (f.2 j hj).2.1,fun j hj => (f.2 j hj).2.2.2.1,
    fun j hj => (f.2 j hj).2.2.2.2,fun j hj => (f.2 j hj).2.2.1⟩

end NodePath
end CellAverage
