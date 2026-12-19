import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Molter and Rela, Advances in Mathematics 223 (2010), §1, pp. 673–674.
Does the class of compact planar Kakeya sets have an exact Hausdorff
dimension function? Such a function would give positive measure to
every member of the class and finite measure to at least one member.

Only the restriction of the gauge to nonnegative arguments is used.
Right continuity includes zero. Every cover may use arbitrary sets,
including singletons, and each assigned diameter may be the actual
Euclidean diameter or an upper bound. Monotonicity makes the latter
choice equivalent. The cost of a countable family of nonnegative terms
is at most C precisely when every finite subsum is at most C.
-/

namespace ExactGauge

def Gauge (h : ℝ → ℝ) : Prop :=
  h 0 = 0 ∧ MonotoneOn h (Set.Ici 0) ∧
    ∀ d : ℝ, 0 ≤ d → ContinuousWithinAt h (Set.Ici d) d

def Kakeya (s : Set (ℝ × ℝ)) : Prop :=
  IsCompact s ∧ ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 →
    ∃ p : ℝ × ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, (p.1 + t * u, p.2 + t * v) ∈ s

def CoverCost (s : Set (ℝ × ℝ)) (h : ℝ → ℝ) (δ C : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (U : ι → Set (ℝ × ℝ)) (d : ι → ℝ),
    (∀ i, 0 ≤ d i ∧ d i < δ) ∧
    (∀ i, ∀ x ∈ U i, ∀ y ∈ U i,
      (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 ≤ (d i) ^ 2) ∧
    (∀ p ∈ s, ∃ i, p ∈ U i) ∧
    (∀ t : Finset ι, (∑ i ∈ t, h (d i)) ≤ C)

def FiniteCost (s : Set (ℝ × ℝ)) (h : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → CoverCost s h δ C

def NullCost (s : Set (ℝ × ℝ)) (h : ℝ → ℝ) : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → CoverCost s h δ ε

def Claim : Prop :=
  ¬ ∃ h, Gauge h ∧ (∀ s, Kakeya s → ¬ NullCost s h) ∧
    (∃ s, Kakeya s ∧ FiniteCost s h)

end ExactGauge
