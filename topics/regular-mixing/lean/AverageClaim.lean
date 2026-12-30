import IndependentRegular

/-!
## Addendum to the regular schedule specification

For each admissible system, the same zero-phase regular word w of density θ
and the same real gain g satisfy the finite bounds for all initial laws.
For each such law, the expected averages of w converge to g. Its liminf
equals g, and the liminf of every competing deterministic word is at most g.

The objective takes the liminf after expectation, as in van der Laan,
TI 2010-036/4, equation (1), p. 6. For positive horizons each average lies
between the smallest and largest of the four rewards. Hence the set of
eventual lower bounds is nonempty and bounded above. The value assigned
at horizon zero by real division has no effect on either limit.
-/

namespace AverageControl

open IndependentRegular

noncomputable section

def average (P : Kernel) (r : Rewards) (w : Schedule) (p : ℝ) (n : ℕ) : ℝ :=
  total P r w p n / (n : ℝ)

/-- The real supremum of the eventual lower bounds of a bounded sequence. -/
def liminf (a : ℕ → ℝ) : ℝ :=
  sSup {b : ℝ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → b ≤ a n}

def Claim : Prop :=
  ∀ (P : Kernel) (r : Rewards), Stochastic P → Contracting P →
    ∃ (w : Schedule) (θ g : ℝ),
      0 ≤ θ ∧ θ ≤ 1 ∧ ZeroPhase w θ ∧ Regular w θ ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ,
        ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ n : ℕ,
          (n : ℝ) * (g - ε) - B ≤ total P r w p n ∧
          ∀ v : Schedule, total P r v p n ≤ (n : ℝ) * (g + ε) + B) ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          |average P r w p n - g| < ε) ∧
        liminf (average P r w p) = g ∧
        ∀ v : Schedule, liminf (average P r v p) ≤ g

end
end AverageControl
