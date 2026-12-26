import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-! Finite Euclidean coordinates adapted from the linear composition proof. -/

noncomputable section

namespace Average

abbrev V (n : ℕ) := Fin n → ℝ
def dot {n : ℕ} (x y : V n) := ∑ i, x i * y i
def sq {n : ℕ} (x : V n) := dot x x

/-- Global first-order strong convexity and the unit Lipschitz bound for
the gradient in squared Euclidean distance. -/
def Model {n : ℕ} (μ : ℝ) (g : V n → ℝ) (G : V n → V n) : Prop :=
  (∀ x y, g x + dot (G x) (y - x) + μ / 2 * sq (y - x) ≤ g y) ∧
  (∀ x y, sq (G x - G y) ≤ sq (x - y))

end Average
