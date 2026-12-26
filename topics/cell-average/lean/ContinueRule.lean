import Connected
import OpenNodes
import CloseAll

noncomputable section
namespace CellAverage

/-- With the boundary and determinant exclusions in hand, the
initial configuration of positive simple nodes propagates all the
way to any positive unequal weight. -/
theorem NodePath.continues {n : ℕ} (g : NodePath n) (u : ℝ)
    (lo : 0 < u) (hi : u ≤ 1) : g.good u :=
  propagate_interval g.good g.start
    (fun _ a b _ c d => NodePath.closed a b c d)
    (fun _ a b _ c d => NodePath.propagates a b c d)
    u lo hi

/-- A conditional reduction. The construction and the nonvanishing
estimates for the polynomial family remain assumptions. -/
theorem via_path : PathTest := by
  rintro k ⟨g⟩
  apply via_intersections
  intro u lo hi
  obtain ⟨x,y,h⟩ := g.continues u lo hi.le
  exact ⟨g.a u,⟨g.data lo hi.le h⟩⟩

#print axioms local_node
#print axioms NodePath.continues
#print axioms via_path

end CellAverage
