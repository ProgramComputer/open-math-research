import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# The two-curvature ADMM primal residual conjecture

Zamani, Abbaszadehpeivasti and de Klerk, Mathematical Programming 208 (2024),
243–276, doi:10.1007/s10107-023-02037-0. See Algorithm 1 on p. 244, Definition 1
on p. 246, Theorem 3 on p. 255 and the second conjectured inequality on p. 261.

A proper objective is represented by its effective domain and its real values
on that domain. Values off the domain are ignored. In particular the initial
point of the second block need not have finite objective value.
-/

open scoped InnerProductSpace
namespace Admm

/-- The domain is convex and the objective satisfies the segment inequality for
strong convexity of modulus c relative to the seminorm induced by A. This is
the Jensen form of convexity after subtracting half c times the squared seminorm.
The endpoints are tautologies. -/
def Relative {X H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Set X) (f : X → ℝ) (A : X →ₗ[ℝ] H) (c : ℝ) : Prop :=
  ∀ u ∈ D, ∀ v ∈ D, ∀ s : ℝ, 0 < s → s < 1 →
    (1 - s) • u + s • v ∈ D ∧
    f ((1 - s) • u + s • v) ≤
      (1 - s) * f u + s * f v - c / 2 * s * (1 - s) * ‖A (u - v)‖ ^ 2

/-- Last-iterate primal residual for unscaled, unrelaxed two-block ADMM.
The reference point is feasible and minimizes the Lagrangian at its multiplier.
Each block update attains the indicated minimum. These hypotheses suffice to
state the bound without requiring closedness, nonzero maps or finite dimension. -/
def Claim : Prop :=
  ∀ {X Z H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Set X) (E : Set Z) (f : X → ℝ) (g : Z → ℝ)
    (A : X →ₗ[ℝ] H) (B : Z →ₗ[ℝ] H) (b : H)
    (c₁ c₂ t : ℝ) (N : ℕ) (xs : X) (zs : Z) (ls : H)
    (x : ℕ → X) (z : ℕ → Z) (l : ℕ → H),
    0 < c₁ → 0 < c₂ → 0 < t → t ≤ c₁ → 4 ≤ N →
    Relative D f A c₁ → Relative E g B c₂ →
    xs ∈ D → zs ∈ E → A xs + B zs = b →
    (∀ u ∈ D, ∀ v ∈ E, f xs + g zs ≤ f u + g v + ⟪ls, A u + B v - b⟫_ℝ) →
    (∀ k < N,
      x (k + 1) ∈ D ∧ z (k + 1) ∈ E ∧
      (∀ u ∈ D,
        f (x (k + 1)) + ⟪l k, A (x (k + 1))⟫_ℝ +
            t / 2 * ‖A (x (k + 1)) + B (z k) - b‖ ^ 2 ≤
          f u + ⟪l k, A u⟫_ℝ + t / 2 * ‖A u + B (z k) - b‖ ^ 2) ∧
      (∀ v ∈ E,
        g (z (k + 1)) + ⟪l k, B (z (k + 1))⟫_ℝ +
            t / 2 * ‖A (x (k + 1)) + B (z (k + 1)) - b‖ ^ 2 ≤
          g v + ⟪l k, B v⟫_ℝ + t / 2 * ‖A (x (k + 1)) + B v - b‖ ^ 2) ∧
      l (k + 1) = l k + t • (A (x (k + 1)) + B (z (k + 1)) - b)) →
    ‖A (x N) + B (z N) - b‖ ≤
      Real.sqrt (‖l 0 - ls‖ ^ 2 + t ^ 2 * ‖B (z 0 - zs)‖ ^ 2) /
        ((N : ℝ) * t + c₁ * c₂ / (c₁ + c₂))

end Admm
