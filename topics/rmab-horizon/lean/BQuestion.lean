import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Narasimha and Gast, arXiv:2511.08097v2, Conjecture 1 and (15).
Specialization to identical three-state arms and a half budget. Lists in
coordinate order encode joint states and actions. Rewards are unnormalized
until the average in (2).
-/

noncomputable section
namespace Bandit

inductive State where | A | B | D
open State

def reset (δ : ℝ) : State → Bool → ℝ
  | A, false | B, true => 1
  | D, false => δ
  | _, _ => 0

def row (δ : ℝ) (s : State) (a : Bool) : State → ℝ
  | A | B => reset δ s a / 2
  | D => 1 - reset δ s a

def sum3 (f : State → ℝ) := f A + f B + f D

def step (δ : ℝ) (s : State) (a : Bool) (f : State → ℝ) :=
  sum3 fun y => row δ s a y * f y

def two (δ : ℝ) (s : State) (a b : Bool) (y : State) :=
  step δ s a fun z => row δ z b y

def overlap (δ : ℝ) (s t : State) (a b : Bool) :=
  sum3 fun y => min (two δ s a b y) (two δ t false false y)

def Valid (δ : ℝ) : Prop :=
  (∀ s a, (∀ y, 0 ≤ row δ s a y) ∧ sum3 (row δ s a) = 1) ∧
  ∀ s y, 0 < two δ s false false y

def Mixing (δ : ℝ) : Prop :=
  (∀ s t a b, 1/2 ≤ overlap δ s t a b) ∧
  ∃ s t a b, overlap δ s t a b = 1/2

def reward : State → ℝ
  | D => 0
  | _ => 1

abbrev Occ := State → Bool → ℝ

def mass (x : Occ) (s : State) := x s false + x s true

def normalized (x : Occ) : Prop :=
  (∀ s a, 0 ≤ x s a) ∧ sum3 (mass x) = 1

def stationary (δ : ℝ) (x : Occ) : Prop :=
  ∀ y, mass x y = sum3 fun s =>
    x s false * row δ s false y + x s true * row δ s true y

def payoff (x : Occ) := sum3 fun s => mass x s * reward s

def active (x : Occ) := sum3 fun s => x s true

/-- Equations (4)–(6). The upper bound even drops balance and budget,
certifying optimality of zero prices on both sets of constraints. -/
def LP (δ : ℝ) (n : ℕ) : Prop :=
  (∃ xs : List Occ, xs.length = n ∧
    (∀ x ∈ xs, normalized x ∧ stationary δ x) ∧
    (xs.map active).sum ≤ (n : ℝ)/2 ∧ (xs.map payoff).sum = (n : ℝ)) ∧
  ∀ xs : List Occ, xs.length = n → (∀ x ∈ xs, normalized x) →
    (xs.map payoff).sum ≤ (n : ℝ)

abbrev Config := List State
abbrev Action := List Bool

def live : Config → ℝ
  | [] => 0
  | x :: xs => reward x + live xs

def pulls : Action → ℝ
  | [] => 0
  | a :: as => (if a then 1 else 0) + pulls as

/-- Product expectation (1). The mismatched cases are unreachable. -/
def joint (δ : ℝ) : Config → Action → (Config → ℝ) → ℝ
  | [], _, f => f []
  | _ :: _, [], _ => 0
  | x :: xs, a :: as, f =>
    step δ x a fun y => joint δ xs as fun ys => f (y :: ys)

abbrev Policy := Config → List (Action × ℝ)

def feasible (n : ℕ) (π : Policy) : Prop :=
  ∀ s, List.length s = n →
    ((π s).map Prod.snd).sum = 1 ∧
    ∀ aw ∈ π s, 0 ≤ aw.2 ∧ aw.1.length = n ∧ pulls aw.1 ≤ (n : ℝ)/2

/-- A schedule of randomized feedback rules, including constant and
periodic schedules. The start time advances in the recursion. -/
abbrev Schedule := ℕ → Policy

def total (δ : ℝ) (π : Schedule) : ℕ → ℕ → Config → ℝ
  | 0, _, _ => 0
  | t+1, i, s => live s +
    ((π i s).map fun aw => aw.2 * joint δ s aw.1 (total δ π t (i+1))).sum

/-- The limit in (2), with the two positive denominators cleared. -/
def Gain (δ : ℝ) (π : Schedule) (s : Config) (g : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → 0 < t →
    |total δ π t 0 s - g * t * s.length| ≤ ε * t * s.length

end Bandit
