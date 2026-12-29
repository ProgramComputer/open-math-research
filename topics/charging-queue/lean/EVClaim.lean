import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Zhang, Chen, Han and Cao, arXiv:1301.2457v1, Conjecture 1.
Unit time, energy, storage and deterministic arrivals. There are two chargers.
The state before observing the new renewable arrival and price is the queue
and battery pair. The current arrival joins the queue after service. -/
namespace EV
noncomputable section

structure State where
  q : ℕ
  b : ℕ

structure Move where
  k : ℕ
  w : ℕ

abbrev History := List (State × ℕ × ℕ × Move)

def legal (g : Bool) (s : State) (a : Move) : Prop :=
  a.k ≤ min s.q 2 ∧ a.w ≤ s.b ∧ (g = true → a.w = min a.k s.b)

def step (s : State) (r : ℕ) (a : Move) : State :=
  ⟨s.q - a.k + 1, min 1 (s.b - a.w + r)⟩

structure Law (g : Bool) (s : State) where
  support : Finset Move
  weight : Move → ℝ
  pos : ∀ a ∈ support, 0 ≤ weight a
  valid : ∀ a ∈ support, legal g s a
  mass : ∑ a ∈ support, weight a = 1

/-- A policy can depend on the entire observed history, the queue and stock,
the current renewable arrival r, and the current price p, in this order. -/
abbrev Policy (g : Bool) := History → (s : State) → ℕ → ℕ → Law g s

abbrev Fee := State → ℕ → Move → ℝ

def grid : Fee := fun _ p a => (p : ℝ) * ((a.k - a.w : ℕ) : ℝ)
def queue : Fee := fun s _ _ => (s.q : ℝ)

variable {g : Bool}

def period (P : Policy g) (f : Fee) (next : History → State → ℝ)
    (l : History) (s : State) (r p : ℕ) : ℝ :=
  let D := P l s r p
  ∑ a ∈ D.support, D.weight a *
    (f s p a + next ((s,r,p,a)::l) (step s r a))

/-- Independent fair replenishments and prices, fresh at every later slot. -/
def future (P : Policy g) (f : Fee) : ℕ → History → State → ℝ
  | 0 => fun _ _ => 0
  | n+1 => fun l s =>
    let F := period P f (future P f n) l s
    (F 0 1 + F 0 3 + F 1 1 + F 1 3) / 4

/-- Expected total over n slots. Fix the initial state, including r = 0, p = 1. -/
def amount (P : Policy g) (f : Fee) : ℕ → ℝ
  | 0 => 0
  | n+1 => period P f (future P f n) [] ⟨1,0⟩ 0 1

/-- The limsup of expected averages is at most d. Clear the positive horizon. -/
def cap (P : Policy g) (f : Fee) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → amount P f n ≤ n * (d + ε)

def optimum (g : Bool) (d : ℝ) : Prop :=
  (∃ P : Policy g, cap P grid (7/8) ∧ cap P queue d) ∧
  ∀ P : Policy g, cap P grid (7/8) → ∀ e : ℝ, cap P queue e → d ≤ e

def Claim : Prop :=
  optimum false 1 ∧ optimum true (9/8) ∧ (1 : ℝ) < 9/8

end
end EV
