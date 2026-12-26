import NodeWeight
import TailLogic

noncomputable section
namespace CellAverage

variable {n : ℕ} {g : NodePath n} {u : ℝ} {v : ℕ → ℝ}

def NodePath.good (g : NodePath n) (u : ℝ) : Prop :=
  ∃ x y, GoodNodes n u (g.a u) (g.q u) (g.b u) x y

def interiorSeq (v : ℕ → ℝ) := ∀ i, 0 < v i ∧ v i ≤ 1

/-- One subsequence suffices for every coordinate of every labeled node. -/
theorem select_nodes {m : ℕ} {X Y : ℕ → ℕ → ℝ}
    (hx : ∀ i j, j < m → |X i j| < 1) (hy : ∀ i j, j < m → |Y i j| < 1) :
    ∃ (σ : ℕ → ℕ) (x y : ℕ → ℝ), (∀ i, i ≤ σ i) ∧
    ∀ j < m, Near (fun i => X (σ i) j) (x j) ∧ Near (fun i => Y (σ i) j) (y j) := by
  let A : ℕ → Table := fun i j k =>
    if j < m then if k = 0 then X i j else Y i j else 0
  have b (i j k : ℕ) (_ : j ≤ m+1) (_ : k ≤ m+1) : |A i j k| ≤ 1 := by
    unfold A
    split
    · rename_i h
      split
      · exact (hx i j h).le
      exact (hy i j h).le
    simp
  obtain ⟨σ,B,hσ,z⟩ := table_compact _ _ b
  refine ⟨σ, (fun j => B j 0), (fun j => B j 1), hσ, ?_⟩
  intro j hj
  constructor
  · simpa [A,hj] using z j 0 (by omega) (by omega)
  simpa [A,hj] using z j 1 (by omega) (by omega)

namespace NodePath

theorem tends_q (g : NodePath n) (lo : 0 < u) (hi : u ≤ 1) (iv : interiorSeq v)
    (hv : Near v u) : TendsPoly (fun i => g.q (v i)) (g.q u) :=
  fun w => g.coefQ w u lo hi v iv hv

theorem tends_b (g : NodePath n) (lo : 0 < u) (hi : u ≤ 1) (iv : interiorSeq v)
    (hv : Near v u) : TendsPoly (fun i => g.b (v i)) (g.b u) :=
  fun w => g.coefB w u lo hi v iv hv

theorem seq_degQ (g : NodePath n) (iv : interiorSeq v) : ∀ i, Degree n (g.q (v i)) :=
  fun i => g.degreeQ _ (iv i).1 (iv i).2

theorem seq_degB (g : NodePath n) (iv : interiorSeq v) : ∀ i, Degree (n+1) (g.b (v i)) :=
  fun i => g.degreeB _ (iv i).1 (iv i).2

end NodePath
end CellAverage
