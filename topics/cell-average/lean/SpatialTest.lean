import AuxTest
import BlockTest

noncomputable section
namespace CellAverage

/-- The correction in the even auxiliary polynomial, written in
terms of the coefficients c,d of the two pairs of side averages. -/
def bend (n : ℕ) (c d : ℝ) :=
  3*(1-c*capacity n)*(1-d)*(1+c)*(n:ℝ)*((n:ℝ)-1) /
    (2*(1-6*d)*(1-c)*(2*(n:ℝ)+1)*(2*(n:ℝ)-1)*(1-c*capacity (n-2)))

def second (n : ℕ) (u : ℝ) :=
  let c := (1+u)*blockRate n u
  let d := (1-u)*blockRate n u
  aux n c d (bend n c d)

/-- Boundary and zero-weight exclusions at the normalized stationary
polynomial in one parity class. The polynomial family and the nodes
are not inputs to the test. -/
def Exclusion (n : ℕ) : Prop :=
  ∀ (u : ℝ), 0 < u → u < 1 → ∀ q : Poly, BlockRoot n u q → val q 1 1 = 1 →
    ∀ s r, |s| ≤ 1 → |r| ≤ 1 → val q s r = 0 → val (second n u) s r = 0 →
      |s| < 1 ∧ |r| < 1 ∧ residual u (blockRate n u) (detPoly q (second n u) s r) ≠ 0

def SpatialTest : Prop :=
  ∀ k : ℕ, 2 ≤ k/2 → Exclusion (k/2) →
    ∀ θ : ℝ, -1 ≤ θ → θ ≤ 1 → OriginalOCAD.AtDegree k θ

end CellAverage
