import BQuestion

/-!
# Forward Euler at zero risk aversion

At p=1 the pre-unit rate is F+l. The post-unit rate is F-1+bl
in both delayed branches (including the value zero of the delay).
Before rejection the inverse branch cannot be entered. This unrolled
recursion also defines the grid after the first failure, so that the
two signs can be specified without any stopping-time convention.

The step is 1/n. Use j=n to switch before the step at 1 and j=n+1
to use the pre-unit rate at that grid point as well.
-/
noncomputable section
namespace Card

def grid (m : Market) (n j : ℕ) (l : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 =>
    let f := grid m n j l k
    f + (if k < j then f+l else f-1+m.b*l)/(n:ℝ)

def gridSignal (m : Market) (n j : ℕ) (l : ℝ) :=
  grid m n j l j - 1 + m.b*l

def GridAt (m : Market) (n j : ℕ) (y : ℝ) : Prop :=
  Interior y ∧ Converges (gridSignal m n j) y ∧
    ∀ l, Interior l →
      ((∃ k, 1 < grid m n j l k) ↔ y < l) ∧
      ((∃ k, grid m n j l (k+1) < grid m n j l k) ↔ l < y) ∧
      (gridSignal m n j l = 0 ↔ l = y)

/-- Includes n=100 from the paper. The two exact bisection limits
strictly straddle the optimum, with width below 2/n. -/
def GridClaim : Prop :=
  ∀ m : Market, m.p = 1 → ∀ n : ℕ, 0 < n →
    ∃ x y z, Interior x ∧ (∀ C, 0 < C → Best m C (ratio m x)) ∧
      GridAt m n n y ∧ GridAt m n (n+1) z ∧
      z < x ∧ x < y ∧ y-z < 2/(n:ℝ)

def Result : Prop := ExactClaim ∧ GridClaim
end Card
