import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Basic

/-!
# The odd-order threshold conjecture for stability polynomials

We use the polynomials of Ketcheson's dissertation (2009), §2.4, p. 13
and Definition 4.2.1, p. 40. A member `i : Fin k` denotes lag `i.val + 1`.
<https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=35>
-/

noncomputable section

namespace Threshold
open Polynomial

/-- Stability polynomials as in (2.16). Every derivative, including the
polynomial itself, must be nonnegative on the common interval `(-r, 0]`
as in Definition 3.2.1, p. 23.
Rows one through `p` are (2.19). Row zero enforces the constant term of
(2.17), equivalently the consistency equation (4.9a). -/
def PolyFeasible (s k p : ℕ) (r : ℝ) : Prop :=
  ∃ ψ : Fin k → ℝ[X], (∀ i, (ψ i).natDegree ≤ s) ∧
    (∀ i (x : ℝ), -r < x → x ≤ 0 → ∀ j : ℕ, 0 ≤ (derivative^[j] (ψ i)).eval x) ∧
    ∀ q : ℕ, q ≤ p →
      (∑ i : Fin k, ∑ l ∈ Finset.range (q + 1), (ψ i).coeff l *
        ((k : ℝ) - (↑(i.val + 1) : ℝ)) ^ (q - l) / (q - l).factorial) =
        (k : ℝ) ^ q / q.factorial

/-- Optimal threshold factor, via (4.4)–(4.6) and Corollary 4.4.1.
The same positive radius must work for every lag. The value is zero
if the tuple conditions admit no positive radius. -/
def polyR (s k p : ℕ) : ℝ :=
  sSup (insert 0 {r : ℝ | 0 < r ∧ PolyFeasible s k p r})

/-- Conjecture 4.5.1, §4.5.3, p. 48, for the polynomial thresholds.
<https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=70> -/
def PolyClaim : Prop :=
  ∀ s n : ℕ, 1 ≤ s → ∃ k₀ : ℕ, 1 ≤ k₀ ∧
    ∀ k : ℕ, k₀ ≤ k → polyR s k (2 * n + 1) = polyR s k₀ (2 * n + 1)

end Threshold
