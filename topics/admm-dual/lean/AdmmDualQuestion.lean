import AdmmQuestion

/-!
# The two-curvature ADMM dual objective conjecture

Zamani, Abbaszadehpeivasti and de Klerk, Mathematical Programming 208 (2024),
243–276, doi:10.1007/s10107-023-02037-0. See Algorithm 1 and the Lagrangian
on p. 244, Definition 1 on p. 246, Theorem 3 on p. 255 and the first
conjectured inequality after Example 3 on p. 261. We state the case of two
positive moduli. The case of zero second modulus is Theorem 3.

The sets D and E are the effective domains of the objectives. Their values
outside these sets play no role. We use the segment form of relative strong
convexity from AdmmQuestion. The hypotheses allow general real inner product
spaces and linear maps. They require a saddle point and attainment in both
block updates, without requiring closedness, finite dimension or nonzero maps.
-/

open scoped InnerProductSpace
namespace Admm

/-- The saddle point gives the optimal dual value f xs + g zs. We compare it
with every value of the unaugmented Lagrangian at the final multiplier.
Competitors need only belong to the two effective domains. Taking the infimum
gives the dual objective bound even if the infimum is unattained. -/
def DualClaim : Prop :=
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
    ∀ u ∈ D, ∀ v ∈ E,
      f xs + g zs - (f u + g v + ⟪l N, A u + B v - b⟫_ℝ) ≤
        (‖l 0 - ls‖ ^ 2 + t ^ 2 * ‖B (z 0 - zs)‖ ^ 2) /
          (4 * (N : ℝ) * t + 2 * c₁ * c₂ / (c₁ + c₂))

end Admm
