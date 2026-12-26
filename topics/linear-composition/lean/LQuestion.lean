import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Testing the two conjectures for one gradient step on a linear composition

Nizar Bousselmi, Julien M. Hendrickx and François Glineur,
*Interpolation Conditions for Linear Operators and Applications to Performance
Estimation Problems*, SIAM J. Optim. 34 (2024), 3033–3063.
<https://doi.org/10.1137/23M1575391>

This independent statement uses the original function classes in §2 and §4.1.
It specializes (GM) to one step with smoothness, operator norm bound and
initial distance bound all normalized to one. Conjectures 4.1 and 4.2 appear
on pp. 3046–3047. One feasible example can separate both proposed values
without assuming that the supremum over either class is attained.
-/

noncomputable section

namespace Composition

abbrev V (n : ℕ) := Fin n → ℝ
def dot {n : ℕ} (x y : V n) := ∑ i, x i * y i
def sq {n : ℕ} (x : V n) := dot x x

/-- Global first-order strong convexity and the unit Lipschitz bound for
the gradient in squared Euclidean distance. -/
def Model {n : ℕ} (μ : ℝ) (g : V n → ℝ) (G : V n → V n) : Prop :=
  (∀ x y, g x + dot (G x) (y - x) + μ / 2 * sq (y - x) ≤ g y) ∧
  (∀ x y, sq (G x - G y) ≤ sq (x - y))

/-- The witness has derivative v ↦ ⟨G(y),v⟩ at every y. The same δ works
uniformly at all base points. Squaring expresses the remainder estimate
without choosing a norm on the function space of coordinates. -/
def Derivative {n : ℕ} (g : V n → ℝ) (G : V n → V n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y v : V n, sq v ≤ δ ^ 2 →
    (g (y + v) - g y - dot (G y) v) ^ 2 ≤ ε ^ 2 * sq v

def LinearMapOn {n : ℕ} (M : V n → V n) : Prop :=
  (∀ x y, M (x + y) = M x + M y) ∧ (∀ (c : ℝ) x, M (c • x) = c • M x)

/-- A square example belongs to the general operator class in (2.3).
The identity in all x and y makes A the Euclidean adjoint of M. -/
def Contraction {n : ℕ} (M A : V n → V n) : Prop :=
  LinearMapOn M ∧ LinearMapOn A ∧ (∀ x y, dot (M x) y = dot x (A y)) ∧
  ∀ x, sq (M x) ≤ sq x

/-- Additional conditions on the same linear map. These quadratic form
inequalities are the two Loewner bounds in (2.3) for the symmetric class. -/
def Symmetric {n : ℕ} (m : ℝ) (M : V n → V n) : Prop :=
  (∀ x y, dot (M x) y = dot x (M y)) ∧
  ∀ x, m * sq x ≤ dot (M x) x ∧ dot (M x) x ≤ sq x

/-- One bound U applies to all real scalar contractions in all dimensions.
This includes zero, every scaling in (4.6) with m = 0 and either sign in
the general class. The minimizer z is for the composition. -/
def ScalarBound (μ h U : ℝ) : Prop :=
  ∀ {n : ℕ} (α : ℝ), α ^ 2 ≤ 1 →
    ∀ (g : V n → ℝ) (G : V n → V n), Model μ g G → ∀ x z,
      (∀ y, g (α • z) ≤ g (α • y)) → sq (x - z) ≤ 1 →
      g (α • (x - h • (α • G (α • x)))) - g (α • z) ≤ U

/-- Equation (4.9) and its specified interval for N = 1. -/
def Root (μ t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 / μ ∧ (1 - μ) * (1 - μ * t) ^ 3 = 1 - 3 * μ * t

/-- Squared projection of √(h₀/h) onto [m,1]. Squaring preserves order
on nonnegative reals, so the squared endpoints give the same clamp. -/
def scaleSq (m h h₀ : ℝ) : ℝ := min 1 (max (m ^ 2) (h₀ / h))

/-- The negative exponent in (4.8) is the reciprocal of a square for N = 1. -/
def Formula (μ m h h₀ : ℝ) : ℝ :=
  let b := scaleSq m h h₀
  (1 / 2) * max (μ * b / (μ - 1 + ((1 - μ * b * h) ^ 2)⁻¹)) ((1 - h) ^ 2)

/-- One feasible run beats a uniform upper bound for both scaling classes
in Conjecture 4.1 and both branches in Conjecture 4.2. The side conditions
exclude singularities in (4.8). The starting point x and minimizer z
satisfy the normalization of (PEP) on p. 3036. -/
def Counterexample : Prop :=
  ∃ μ m h h₀ U : ℝ,
    0 < μ ∧ μ ≤ 1 ∧ 0 ≤ m ∧ m ≤ 1 ∧ m = 0 ∧ 0 < h ∧ h < 2 ∧
    Root μ h₀ ∧ (∀ t, Root μ t → t = h₀) ∧
    1 - μ * scaleSq m h h₀ * h ≠ 0 ∧
    0 < μ - 1 + ((1 - μ * scaleSq m h h₀ * h) ^ 2)⁻¹ ∧
    ScalarBound μ h U ∧
    ∃ (n : ℕ) (M A : V n → V n) (g : V n → ℝ) (G : V n → V n) (x z : V n),
      Contraction M A ∧ Symmetric m M ∧ Model μ g G ∧ Derivative g G ∧
      (∀ y, g (M z) ≤ g (M y)) ∧ sq (x - z) ≤ 1 ∧
      U < g (M (x - h • A (G (M x)))) - g (M z) ∧
      Formula μ m h h₀ < g (M (x - h • A (G (M x)))) - g (M z)

end Composition
