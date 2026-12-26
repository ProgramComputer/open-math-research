import RowStartTest

noncomputable section
namespace CellAverage

/-- At u=1 the annihilation condition supplies all x moment
equations when f has exact degree n. The y row is an ordinary
degree-(n+1) orthogonal polynomial for the uniform integral. -/
def RowBridgeTest : Prop :=
  ∀ (n : ℕ) (a : ℝ) (f g v : RowFn), 0 < n →
    RowDegree n f → f (entry n) ≠ 0 →
    (∀ p, Degree n p → residual 1 a (product (rowXPoly f) p) = 0) →
    RowDegree (n+1) g → g ≠ 0 → (∀ i < n+1, g (fun j => moment (j+i)) = 0) →
    RowDegree 1 v → ∃ x y, GoodNodes n 1 a (rowXPoly f) (rowAux f g v) x y

end CellAverage
