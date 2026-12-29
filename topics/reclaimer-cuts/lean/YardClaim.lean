import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Angelelli, Kalinowski, Kapoor and Savelsbergh, Conjecture 1.
The two populated pads and their left-to-right orders are fixed here.
Times are in twentieths of a time unit. The speed limit in these
coordinates is one distance unit per tick. Service takes twenty ticks
per unit. A finite route may have any number of turns and waits. -/

noncomputable section
namespace Yard

inductive Job where
  | first
  | second
  | opposite
deriving DecidableEq

open Job

def padA : List Job := [first, second]
def padB : List Job := [opposite]

def interval : Job → ℝ × ℝ
  | first => (190,199)
  | second => (199,200)
  | opposite => (189,198)

structure Leg where
  dest : ℝ
  time : ℝ
  work : Option Job

def legal (x : ℝ) (a : Leg) : Prop :=
  0 ≤ a.dest ∧ a.dest ≤ 200 ∧ 0 ≤ a.time ∧
    match a.work with
    | none => x = a.dest ∨ a.dest-x = a.time ∨ x-a.dest = a.time
    | some j =>
        let (l,r) := interval j
        a.time = 20*(r-l) ∧
          ((x = l ∧ a.dest = r) ∨ (x = r ∧ a.dest = l))

abbrev Route := List Leg

/-- Relaxation for the lower bound. Off service, a competitor need only
respect the speed limit. This allows redundant passes at unit speed. -/
def permitted (x : ℝ) (a : Leg) : Prop :=
  0 ≤ a.dest ∧ a.dest ≤ 200 ∧ 0 ≤ a.time ∧
    match a.work with
    | none => x-a.dest ≤ a.time ∧ a.dest-x ≤ a.time
    | some j =>
        let (l,r) := interval j
        a.time = 20*(r-l) ∧
          ((x = l ∧ a.dest = r) ∨ (x = r ∧ a.dest = l))

def trip (rule : ℝ → Leg → Prop) : ℝ → ℝ → ℝ → Route → Prop
  | x, z, T, [] => x = z ∧ T = 0
  | x, z, T, a :: as => rule x a ∧ trip rule a.dest z (T-a.time) as

def position (x t : ℝ) : Route → ℝ
  | [] => x
  | a :: as => if t ≤ a.time then x+(a.dest-x)*t/a.time
    else position a.dest (t-a.time) as

def jobs (A : Route) := A.filterMap Leg.work

def schedule (T : ℝ) (A B : Route) : Prop :=
  trip legal 0 0 T A ∧ trip legal 200 200 T B ∧
  (∀ j : Job, (jobs A ++ jobs B).count j = 1) ∧
  ∀ t : ℝ, 0 ≤ t → t ≤ T → position 0 t A ≤ position 200 t B

/-- Each pad assigns an initial segment to the machine based at zero. -/
def cuts (A : Route) (i j : ℕ) : Prop :=
  i ≤ padA.length ∧ j ≤ padB.length ∧
  ∀ z : Job, z ∈ jobs A ↔ z ∈ padA.take i ∨ z ∈ padB.take j

def Claim : Prop :=
  ∃ A B : Route, schedule 419 A B ∧ jobs A ≠ [] ∧ jobs B ≠ [] ∧
    ∀ (T : ℝ) (C : Route), trip permitted 0 0 T C →
      ∀ i j, cuts C i j →
        ((0 < i ∧ 0 < j) ∨ jobs C ≠ [] ∨ 0 < i+j) →
        567 ≤ T ∧ 4 * (419:ℝ) < 3 * T

end Yard
end
