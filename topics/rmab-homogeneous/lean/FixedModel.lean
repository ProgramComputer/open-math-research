import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Gast and Narasimha, COLT 2025, pp. 3–7 and 18–19.
A fixed six-state homogeneous arm. The two values of the last argument
of `next` each have probability 1/2, including for deterministic rows.
-/
noncomputable section
namespace FixedArm
inductive State where | A | B | D | W | G | H
  deriving DecidableEq
open State

def next : State → Bool → Bool → State
  | A, false, z | B, true, z | W, true, z | G, false, z | H, true, z =>
      if z then A else B
  | W, false, z => if z then G else H
  | G, true, _ | H, false, _ => W
  | _, _, _ => D

def reward : State → Bool → ℝ
  | A, false | B, true | D, true | W, true | G, false | H, true => 1
  | W, false | G, true | H, false => 7/8
  | _, _ => 0

def kernel (s : State) (a : Bool) (y : State) : ℝ :=
  ((if next s a false = y then 1 else 0) +
   (if next s a true = y then 1 else 0)) / 2

def sum6 (f : State → ℝ) := f A + f B + f D + f W + f G + f H

def law : List Bool → State → State → ℝ
  | [], s, t => if s = t then 1 else 0
  | a :: w, s, t => (law w (next s a false) t + law w (next s a true) t) / 2

def overlap (s t : State) (w : List Bool) :=
  sum6 fun y => min (law w s y) (law [false,false,false,false] t y)

def Valid : Prop :=
  ∀ s a, (0 ≤ reward s a ∧ reward s a ≤ 1) ∧
    (∀ t, 0 ≤ kernel s a t) ∧ sum6 (kernel s a) = 1

def Mixing : Prop :=
  (∀ s t a b c d, 1/4 ≤ overlap s t [a,b,c,d]) ∧
  ∃ s t a b c d, overlap s t [a,b,c,d] = 1/4

/-- Empirical mass on each state, split between the two actions.
The active part is u in (4), the sum of both parts is x. -/
abbrev Occ := State → Bool → ℝ
abbrev Dist := State → ℝ
def mass (z : Occ) (s : State) := z s false + z s true
def active (z : Occ) := sum6 fun s => z s true
def normalized (z : Occ) := (∀ s a, 0 ≤ z s a) ∧ sum6 (mass z) = 1
def validStep (x : Dist) (z : Occ) := normalized z ∧ mass z = x ∧ active z ≤ 1/2
def evolve (z : Occ) (y : State) := sum6 fun s =>
  z s false * kernel s false y + z s true * kernel s true y
def pay (z : Occ) := sum6 fun s =>
  z s false * reward s false + z s true * reward s true

/-- (5) with zero prices certified by dropping balance and budget. -/
def Relaxation : Prop :=
  (∃ z, validStep (evolve z) z ∧ pay z = 1) ∧
  (∀ z, normalized z → pay z ≤ 1) ∧
  ∀ i, max (reward i false) (reward i true) = 1

/-- (7)–(8), with terminal multiplier zero. -/
def Plan : Dist → List Occ → Prop
  | _, [] => True
  | x, z :: zs => validStep x z ∧ Plan (evolve z) zs
def value (l : List Occ) := (l.map pay).sum
def Optimal (x : Dist) (l : List Occ) :=
  Plan x l ∧ ∀ v, Plan x v → v.length = l.length → value v ≤ value l

abbrev Config := List State
abbrev Action := List Bool
def count (s : Config) (i : State) : ℝ := (s.count i : ℝ)
def empirical (s : Config) (i : State) := count s i / s.length
def start (b : ℕ) : Config := List.replicate b W ++ List.replicate b G
def pulls : Action → ℝ
  | [] => 0
  | a :: as => (if a then 1 else 0) + pulls as
def assigned : Config → Action → State → ℝ
  | x :: xs, a :: as, i => (if x = i ∧ a = true then 1 else 0) + assigned xs as i
  | _, _, _ => 0
def payment : Config → Action → ℝ
  | x :: xs, a :: as => reward x a + payment xs as
  | _, _ => 0

/-- A superset of the permitted state counts on an even population.
The cap adjustment in Algorithm 2 preserves u when the budget is integral.
The two integer adjacent bounds are expressed without a floor operation. -/
def Rounded (s : Config) (z : Occ) (a : Action) : Prop :=
  ∃ v : Dist, (∀ i, v i ≤ z i true) ∧ sum6 v = min (active z) (1/2) ∧
    ∀ i, |assigned s a i - s.length * v i| < 1
def First (s : Config) (τ : ℕ) (a : Action) : Prop :=
  ∃ z zs, (z :: zs).length = τ ∧ Optimal (empirical s) (z :: zs) ∧ Rounded s z a

/-- Product expectation for independent fair draws, (1). -/
def joint : Config → Action → (Config → ℝ) → ℝ
  | [], _, f => f []
  | _ :: _, [], _ => 0
  | x :: xs, a :: as, f =>
    (joint xs as (fun ys => f (next x a false :: ys)) +
     joint xs as (fun ys => f (next x a true :: ys))) / 2

abbrev Policy := Config → List (Action × ℝ)
abbrev Schedule := ℕ → Policy
def Feasible (b : ℕ) (π : Policy) : Prop :=
  ∀ s : Config, s.length = 2*b →
    ((π s).map Prod.snd).sum = 1 ∧
    ∀ aw ∈ π s, 0 ≤ aw.2 ∧ aw.1.length = 2*b ∧ pulls aw.1 ≤ (b : ℝ)
def total (π : Schedule) : ℕ → ℕ → Config → ℝ
  | 0, _, _ => 0
  | t+1, i, s => ((π i s).map fun aw => aw.2 *
    (payment s aw.1 + joint s aw.1 (total π t (i+1)))).sum

/-- The limit in (2) with the denominators cleared. -/
def Gain (π : Schedule) (s : Config) (g : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → 0 < t →
    |total π t 0 s - g * t * s.length| ≤ ε * t * s.length
end FixedArm
