import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Function

/-!
# Equal user demands with heterogeneous link latencies

Brun and Doncel, DOI 10.1007/s10479-025-06648-y, §§2.1–2.3 and §6.3, p. 223.
Each row sum is that user's demand. The function on each link includes its cost
coefficient. Neither proportional latencies nor common sets of used links are assumed.
-/

namespace Mixed

noncomputable section

variable {k n : ℕ}

def load (X : Fin k → Fin n → ℝ) (j : Fin n) : ℝ := ∑ u, X u j

def cost (f : Fin n → ℝ → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ j, y j * f j (y j)

def deviation (f : Fin n → ℝ → ℝ) (X : Fin k → Fin n → ℝ)
    (u : Fin k) (z : Fin n → ℝ) : ℝ :=
  ∑ j, z j * f j (load X j - X u j + z j)

/-- No user can reduce its own cost by reallocating its fixed demand. -/
def Nash (f : Fin n → ℝ → ℝ) (X : Fin k → Fin n → ℝ) : Prop :=
  ∀ (u : Fin k) (z : Fin n → ℝ), (∀ j, 0 ≤ z j) → (∑ j, z j) = ∑ j, X u j →
    deviation f X u (X u) ≤ deviation f X u z

/-- Each link has its own increasing, convex, continuously differentiable
latency on nonnegative loads. Only a right derivative is required at zero. -/
structure Regular (f g : Fin n → ℝ → ℝ) : Prop where
  inc : ∀ j, StrictMonoOn (f j) (Set.Ici 0)
  conv : ∀ j, ConvexOn ℝ (Set.Ici 0) (f j)
  deriv : ∀ j t, 0 ≤ t → HasDerivWithinAt (f j) (g j t) (Set.Ici 0) t
  cont : ∀ j, ContinuousOn (g j) (Set.Ici 0)

/-- Equal row sums, with no requirement that the rows themselves coincide. -/
def Symmetric (f : Fin n → ℝ → ℝ) (T : ℝ) (Y : Fin k → Fin n → ℝ) : Prop :=
  (∀ u j, 0 ≤ Y u j) ∧ (∀ u, (∑ j, Y u j) = T / k) ∧ Nash f Y

/-- Fixed total demand, arbitrary nonnegative demand splits, and every
equilibrium in the comparison. This specializes to the two types of §6.3. -/
def Claim : Prop :=
  ∀ (k n : ℕ), 1 ≤ k → 1 ≤ n →
    ∀ (f g : Fin n → ℝ → ℝ), Regular f g → ∀ T : ℝ, 0 < T →
    (∃ Y : Fin k → Fin n → ℝ, Symmetric f T Y) ∧
    ∀ Y : Fin k → Fin n → ℝ, Symmetric f T Y →
    ∀ X : Fin k → Fin n → ℝ, (∀ u j, 0 ≤ X u j) → (∑ j, load X j) = T →
      Nash f X → cost f (load X) ≤ cost f (load Y)

end

end Mixed
