import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Zoll and Grimmer, arXiv:2606.01505v2, equations (1.4), (4.1) and Conjecture 4.4. -/
noncomputable section
namespace Inexact

open Filter
open scoped Topology RealInnerProductSpace

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

def Subgrad (f : E d → ℝ) (x z : E d) : Prop :=
  ∀ y, f x + ⟪z, y-x⟫ ≤ f y

def Smooth (κ q : ℝ) (f : E d → ℝ) : Prop :=
  ∀ (x y z : E d), Subgrad f x z → ∀ δ : ℝ, 0 < δ →
    f y ≤ f x + ⟪z, y-x⟫ + κ * ‖y-x‖^2 / (2 * δ^q) + δ

def Follows (N : ℕ) (x₀ : E d) (g : E d → E d) (x : ℕ → E d) : Prop :=
  x 0 = x₀ ∧ ∀ n, 0 < n → n ≤ N →
    x n - x₀ ∈ Submodule.span ℝ {v | ∃ i < n, g (x i) = v}

/-- A single asymptotic factor works simultaneously for every admissible set of parameters.
The oracle is selected before quantifying over the methods. -/
def Claim : Prop :=
  ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 1) ∧
    ∀ (κ D q : ℝ), 0 < κ → 0 < D → 0 ≤ q → q ≤ 1 →
    ∀ (N d : ℕ), N+1 ≤ d → ∀ x₀ : E d,
    ∃ (f : E d → ℝ) (g : E d → E d) (xstar : E d),
      ConvexOn ℝ Set.univ f ∧ Smooth κ q f ∧
      (∀ x, Subgrad f x (g x)) ∧ (∀ x, f xstar ≤ f x) ∧ ‖xstar-x₀‖ ≤ D ∧
      (q = 0 → ∀ x y z, Subgrad f x z →
        f y ≤ f x + ⟪z, y-x⟫ + κ * ‖y-x‖^2 / 2) ∧
      ∀ x : ℕ → E d, Follows N x₀ g x →
        r (N+1) * (((1+q)^((q-1)/(1+q)) / q^(q/(1+q))) *
          (κ^(1/(1+q)) * D^(2/(1+q))) / ((N+1 : ℕ) : ℝ)^((2-q)/(1+q)))
          ≤ f (x N) - f xstar

end Inexact
