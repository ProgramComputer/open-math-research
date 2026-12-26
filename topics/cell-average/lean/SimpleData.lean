import NodeTest

noncomputable section
namespace CellAverage

structure SimpleNodes (n : ℕ) (q b : Poly) (x y : ℕ → ℝ) : Prop where
  positive : 0 < n
  degreeQ : Degree n q
  degreeB : Degree (n+1) b
  distinct : ∀ i < n*(n+1), ∀ j < n*(n+1), i ≠ j → x j ≠ x i ∨ y j ≠ y i
  zerosQ : ∀ i < n*(n+1), val q (x i) (y i) = 0
  zerosB : ∀ i < n*(n+1), val b (x i) (y i) = 0
  simple : ∀ i < n*(n+1), jac q b (x i) (y i) ≠ 0

/-- A degree-tight collection of simple common zeros forces
nonsingularity of the leading-form matrix. -/
def RankTest : Prop :=
  ∀ (n : ℕ) (q b : Poly) (x y : ℕ → ℝ), SimpleNodes n q b x y → RegularTop n q b

end CellAverage
