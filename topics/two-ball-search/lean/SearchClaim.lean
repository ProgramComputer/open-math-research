import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Lidbetter and Lin, arXiv:1710.05332v1, §2, restricted to two balls.
Kleiner, arXiv:2608.05406v2, p. 10, asks in particular about four boxes.
Boxes are numbered in order of nonincreasing cost. -/
noncomputable section
open Finset
open scoped Classical
namespace PairSearch

/-- A strict total order, to be used on the boxes still possible. -/
structure Ranking where
  lt : ℕ → ℕ → Prop
  irrefl : ∀ i, ¬ lt i i
  trans : ∀ {i j k}, lt i j → lt j k → lt i k
  total : ∀ {i j}, i ≠ j → lt i j ∨ lt j i

/-- Before the first success the history consists entirely of misses.
The first success identifies that history and leaves a one-ball search. -/
structure Play where
  first : Ranking
  last : ℕ → Ranking

/-- The first ball was recovered at i. Each box before i was empty.
Skip those boxes when using the order for the last ball, hidden in j.
The first box i itself is still eligible. -/
def hit (s : Finset ℕ) (c : ℕ → ℝ) (p : Play) (i j : ℕ) :=
  c i + c j + ∑ h ∈ s, if p.first.lt h i ∨ (p.last i).lt h j then c h else 0

def cost (s : Finset ℕ) (c : ℕ → ℝ) (p : Play) (i j : ℕ) :=
  if p.first.lt j i then hit s c p j i else hit s c p i j

/-- Sum over unordered placements including double occupancy.
The argument is symmetric in the applications. -/
def mass (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :=
  ((∑ i ∈ s, ∑ j ∈ s, f i j) + ∑ i ∈ s, f i i) / 2

def law (s : Finset ℕ) (p : ℕ → ℕ → ℝ) :=
  (∀ i ∈ s, ∀ j ∈ s, 0 ≤ p i j ∧ p i j = p j i) ∧ mass s p = 1

def bill (s : Finset ℕ) (c : ℕ → ℝ) (p : ℕ → ℕ → ℝ) (P : Play) :=
  mass s (fun i j => p i j * cost s c P i j)

/-- Prefix r comprises all placements with a ball in one of the boxes
through r. The two balls need not be in distinct boxes. -/
def weights (c : ℕ → ℝ) (r i j : ℕ) := if min i j ≤ r then c i * c j else 0

def Claim : Prop :=
  ∀ (s : Finset ℕ) (c : ℕ → ℝ), s.Nonempty →
    (∀ i ∈ s, 0 < c i) →
    (∀ i ∈ s, ∀ j ∈ s, i ≤ j → c j ≤ c i) →
    ∃ (r : ℕ) (v : ℝ), r ∈ s ∧
      (let q := fun i j => weights c r i j / mass s (weights c r)
       law s q ∧ ∀ P : Play, v ≤ bill s c q P) ∧
      ∀ p, law s p → ∃ P : Play, bill s c p P ≤ v

end PairSearch
end
