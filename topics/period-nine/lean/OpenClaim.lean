import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! D. van der Laan, TI 2010-036/4, equations (1) and (6), Examples 7 and 39.
The operator commits to rules without observing the machine. -/
noncomputable section
open Finset
namespace Machine

inductive Rule where
  | work
  | repair
open Rule
abbrev Policy := ℕ → Rule

/-- The two rows of the transition matrix, restricted to the good column. -/
def fromBad : Rule → ℝ
  | work => 0
  | repair => 3 / 10

def fromGood : Rule → ℝ
  | work => 4 / 5
  | repair => 1

/-- Good probability after one step with initial good probability x. -/
def step (a : Rule) (x : ℝ) := (1 - x) * fromBad a + x * fromGood a

/-- Only work in the good state earns a unit. -/
def reward : Rule → ℝ → ℝ
  | work, x => x
  | repair, _ => 0

def good (p : Policy) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => step (p n) (good p x n)

def total (p : Policy) (x : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, reward (p i) (good p x i)

/-- W W R W R W R W R, starting at time zero. -/
def cycle : Policy := fun i =>
  if i % 9 ∈ ({0,1,3,5,7} : Finset ℕ) then work else repair

def gain : ℝ := 1854185 / 5398383

/-- For each horizon we allow any probability law on action words,
represented by representatives extended arbitrarily past that horizon.
Consistency between horizons is unnecessary for an upper bound. -/
structure Lottery where
  words : ℕ → Finset Policy
  prob : ℕ → Policy → ℝ
  nonneg : ∀ n p, p ∈ words n → 0 ≤ prob n p
  one : ∀ n, ∑ p ∈ words n, prob n p = 1

def expected (L : Lottery) (x : ℝ) (n : ℕ) :=
  ∑ p ∈ L.words n, L.prob n p * total p x n

/-- The liminf of the averages is the supremum of their eventual lower bounds. -/
def eventualLower (f : ℕ → ℝ) : Set ℝ :=
  {r | ∃ m : ℕ, ∀ n : ℕ, m ≤ n → r ≤ f n / (n : ℝ)}

def Claim : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    IsLUB (eventualLower (total cycle x)) gain ∧
    (∀ p : Policy, gain ∈ upperBounds (eventualLower (total p x))) ∧
    (∀ L : Lottery, gain ∈ upperBounds (eventualLower (expected L x))) ∧
    (∀ n : ℕ, (n : ℝ) * gain - 5 ≤ total cycle x n) ∧
    (∀ p : Policy, ∀ n : ℕ, total p x n ≤ (n : ℝ) * gain + 5) ∧
    (∀ L : Lottery, ∀ n : ℕ, expected L x n ≤ (n : ℝ) * gain + 5)

end Machine
end
