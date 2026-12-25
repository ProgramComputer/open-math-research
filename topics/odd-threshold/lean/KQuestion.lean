import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Ketcheson's odd-order threshold conjecture

This statement uses LP 1 in David I. Ketcheson, University of Washington
dissertation (2009), §4.4, pp. 42–43. It depends only on the numerical
order equations and the definition of the optimal threshold.
<https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=64>
-/

noncomputable section

namespace Threshold

/-- Entry in row `q` and column `(i,j)` of (4.13c), with lag `i` counted from one. -/
def orderEntry (k i j q : ℕ) (r : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (q + 1), (q.choose l : ℝ) * ((k : ℝ) - i) ^ (q - l) / r ^ l *
    ∏ t ∈ Finset.range l, ((j : ℝ) - t)

/-- LP 1 at a fixed radius. Row zero is the consistency equation (4.9a).
Rows one through `p` are exactly (4.8). The two indices range independently
over lags 1 to `k` and stages 0 to `s`. -/
def LP (s k p : ℕ) (r : ℝ) : Prop :=
  ∃ γ : Fin k × Fin (s + 1) → ℝ, (∀ a, 0 ≤ γ a) ∧ (∑ a, γ a) = 1 ∧
    ∀ q : ℕ, 1 ≤ q → q ≤ p →
      ∑ a, γ a * orderEntry k (a.1.val + 1) a.2.val q r = (k : ℝ) ^ q

/-- Optimal threshold factor (4.4), expressed via Corollary 4.4.1 and LP 1.
Adjoining zero gives value zero when no positive radius is feasible. -/
def R (s k p : ℕ) : ℝ :=
  sSup (insert 0 {r : ℝ | 0 < r ∧ LP s k p r})

/-- Conjecture 4.5.1, §4.5.3, p. 48. At every fixed stage bound and odd
order, increasing the history eventually leaves the optimal threshold unchanged.
<https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=70> -/
def Claim : Prop :=
  ∀ s n : ℕ, 1 ≤ s → ∃ k₀ : ℕ, 1 ≤ k₀ ∧
    ∀ k : ℕ, k₀ ≤ k → R s k (2 * n + 1) = R s k₀ (2 * n + 1)

end Threshold
