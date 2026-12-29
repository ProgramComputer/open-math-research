import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Schlemm, arXiv:1405.4496v1, Problem 1 and Theorem 1.2(iii).
Use the symmetries at the end of §3 and the antidiagonal in Lemma 3.1.
Only positive tilts strictly before the mode enter the interval test. -/
noncomputable section
namespace Tilt
open Real

def g (p q t : ℝ) :=
  (log ((1 - p + p * exp t) * (1 - q + q * exp t)) - (p + q) * t) / t ^ 2

def mode (p q : ℝ) := log ((1 - p) * (1 - q) / (p * q))

def intervalTest (p q : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < mode p q → 0 < deriv (g p q) t

/-- Include both equal deterministic pairs as endpoints. The other points
on the sides of the parameter square are excluded. -/
def region (p q : ℝ) : Prop :=
  (p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 1) ∨
    (0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧
      (p + q < 1 → intervalTest p q) ∧
      (1 < p + q → intervalTest (1 - p) (1 - q)) ∧
      (p + q = 1 → 3 * (p - q)^2 ≤ 1))

/-- A nonconstant open chord consists of nondegenerate points satisfying
the interval test and the strict version of the antidiagonal condition. -/
def Claim : Prop :=
  ∀ p q u v t : ℝ, region p q → region u v → (p ≠ u ∨ q ≠ v) →
    0 < t → t < 1 →
    let x := (1 - t) * p + t * u
    let y := (1 - t) * q + t * v
    0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ region x y ∧ 3 * (x - y)^2 < 1

end Tilt
end
