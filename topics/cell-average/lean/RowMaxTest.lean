import RowStartTest

noncomputable section
namespace CellAverage

/-- The maximizer at u=1 has a nonnegative residual on every square of
degree at most 2n. This condition forces the first row to have exact
degree n. It suffices here to assume the usual normalization at 1. -/
def RowMaxTest : Prop :=
  ∀ (n : ℕ) (a : ℝ) (f g v : RowFn), 0 < n →
    RowDegree n f → rowVal f 1 = 1 →
    (∀ p, Degree n p → residual 1 a (product (rowXPoly f) p) = 0) →
    (∀ p, Degree n p → 0 ≤ residual 1 a (square p)) →
    RowDegree (n+1) g → g ≠ 0 → (∀ i < n+1, g (fun j => moment (j+i)) = 0) →
    RowDegree 1 v → ∃ x y, GoodNodes n 1 a (rowXPoly f) (rowAux f g v) x y

end CellAverage
