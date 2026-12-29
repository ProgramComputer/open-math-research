import FixedModel

/-!
The published inequality (11) with ε = 1/128, k = 4, ρ = 1/4, α = 1/2.
For b = 3m² the population is 6m² and the square root is 1/m.
We also compare Algorithm 1 at zero prices with one stationary policy.
The first control suffices. We allow every feasible continuation.
-/
noncomputable section
namespace FixedArm

def Separation : Prop :=
  Valid ∧ Mixing ∧ Relaxation ∧
  (∀ b : ℕ, 0 < b →
    (∃ η : Policy, Feasible b η ∧ ∀ t : ℕ,
      total (fun _ => η) t 0 (start b) = 7/8 * t * (start b).length) ∧
    ∀ τ : ℕ, 0 < τ →
      (∃ a : Action, a.length = 2*b ∧ pulls a ≤ (b : ℝ) ∧ First (start b) τ a) ∧
      ∀ π : Schedule, (∀ i, Feasible b (π i)) →
        (∀ aw ∈ π 0 (start b), First (start b) τ aw.1) →
        (∃ C : ℝ, ∀ t : ℕ, total π t 0 (start b) ≤ 3/4 * t * (start b).length + C) ∧
        ∀ g, Gain π (start b) g → g ≤ 3/4) ∧
  (∀ m : ℕ, 30000 ≤ m → ∀ π : Schedule, (∀ i, Feasible (3*m^2) (π i)) →
    ∀ s : Config, s.length = 2*(3*m^2) →
      (∃ C : ℝ, ∀ t : ℕ, total π t 0 s ≤ 35/36 * t * s.length + C) ∧
      ∀ g, Gain π s g → g ≤ 35/36 ∧
        g < 1 - 2*(1/128) - (4/(1/4))*(3+2*4*(1/2)/(1/4))*(1/m))

end FixedArm
