import RowRootTest
import PathTest

noncomputable section
namespace CellAverage

/-- At u=1 the x factor of the residual is I - 2a E. -/
def sideMoment (a : ℝ) (i : ℕ) := moment i - a * (2 * endPt i)

/-- The restriction of the auxiliary polynomial at each zero of f
is g(Y). The two choices at the start use v(Y)=0 or v(Y)=-Y. -/
def rowAux (f g v : RowFn) : Poly := fun w =>
  rowYPoly g w + product (rowXPoly f) (rowYPoly v) w

/-- Sufficient one-variable equations for the starting nodes in NodePath.
For the x equation the extra moment at exponent n+1 is automatic for
the normalized Legendre derivative by parity. -/
def RowStartTest : Prop :=
  ∀ (n : ℕ) (a : ℝ) (f g v : RowFn), 0 < n →
    RowDegree n f → f ≠ 0 → (∀ i ≤ n+1, f (fun j => sideMoment a (j+i)) = 0) →
    RowDegree (n+1) g → g ≠ 0 → (∀ i < n+1, g (fun j => moment (j+i)) = 0) →
    RowDegree 1 v → ∃ x y, GoodNodes n 1 a (rowXPoly f) (rowAux f g v) x y

end CellAverage
