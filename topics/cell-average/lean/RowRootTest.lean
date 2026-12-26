import RowPoly

noncomputable section
namespace CellAverage

/-- Strict positivity is required only on nonzero nonnegative
polynomials up to the stated degree. -/
def RowPositive (d : ℕ) (μ : ℕ → ℝ) : Prop :=
  ∀ f, RowDegree d f → f ≠ 0 → (∀ x, |x| ≤ 1 → 0 ≤ rowVal f x) → 0 < f μ

/-- The initial n entries list the complete set of real zeros. -/
structure RowRoots (n : ℕ) (f : RowFn) (x : ℕ → ℝ) : Prop where
  increasing : ∀ i < n, ∀ j < n, i < j → x i < x j
  inside : ∀ i < n, |x i| < 1
  zeros : ∀ i < n, rowVal f (x i) = 0
  simple : ∀ i < n, rowDeriv f (x i) ≠ 0
  complete : ∀ r : ℝ, rowVal f r = 0 → ∃ i < n, x i = r

/-- For the one-sided rule, use the uniform moments for the Gaussian
nodes and the moments of the density 1-x² for the Lobatto interiors. -/
def OrthogonalRootTest : Prop :=
  ∀ (n : ℕ) (f : RowFn) (μ : ℕ → ℝ), RowDegree n f → f ≠ 0 →
    RowPositive (2*n-1) μ → (∀ i < n, f (fun j => μ (j+i)) = 0) →
    ∃ x : ℕ → ℝ, RowRoots n f x

end CellAverage
