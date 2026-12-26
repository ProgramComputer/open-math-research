import KPolynomial

/-!
# The least history attaining the optimal two-stage threshold

The objective is the one in the paragraph beginning "Furthermore" in
David Ketcheson, *More absolute monotonicity conjectures* (19 May 2012).
<https://mathwiki.kaust.edu.sa/david/More%20absolute%20monotonicity%20conjectures?revision=60b31fb40700086d4f7225810447091afa9e3bb4>

A history of length k allows every lag from 1 through k. The definition
uses the original polynomial order conditions and the common radius of
absolute monotonicity, via `polyR`. The conjecture predicts that the
minimum of this set at order 2m−1 equals m² for every positive m.
-/

noncomputable section
namespace Threshold

def optimalHistories (p : ℕ) : Set ℕ :=
  {k | 1 ≤ k ∧ ∀ l : ℕ, 1 ≤ l → polyR 2 l p ≤ polyR 2 k p}

def squareHistory : Prop :=
  ∀ m : ℕ, 1 ≤ m → IsLeast (optimalHistories (2*m-1)) (m^2)

/-- An eventual quantitative obstruction and the failure of the proposed
universal rule. Existence of a first maximizing history is part of the claim. -/
def HistoryObstruction : Prop :=
  (∀ m : ℕ, 256 ≤ m → ∃ k : ℕ, IsLeast (optimalHistories (2*m-1)) k ∧
    25 * m^2 < 24 * k) ∧ ¬ squareHistory

end Threshold
