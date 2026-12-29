import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Three independent streams, each arriving at rate 1 in units of 1/10000.
The holding costs and service assignments use the order A, B, C.
A and B are dedicated classes. C is the common class.
For each flexible server, 0 means idle, 1 dedicated and 2 common.
For the third server, 0 means idle and 1 common. -/

namespace Dedicated

abbrev State := ℕ × ℕ × ℕ
abbrev Action := Fin 3 × Fin 3 × Fin 2
abbrev Rule := State → Action

def start : State := (1,1,1)
def cost (x : State) := x.1 + x.2.1 + 3 * x.2.2

def common (a : Action) : ℕ :=
  (if a.1 = 2 then 1 else 0) + (if a.2.1 = 2 then 1 else 0) + a.2.2.val

def legal (x : State) (a : Action) : Prop :=
  (a.1 = 1 → 0 < x.1) ∧ (a.2.1 = 1 → 0 < x.2.1) ∧ common a ≤ x.2.2

instance (x : State) (a : Action) : Decidable (legal x a) := by
  unfold legal
  infer_instance

def feasible (π : Rule) : Prop := ∀ x, legal x (π x)

def rateA (a : Action) : ℕ := if a.1 = 1 then 40000 else 0
def rateB (a : Action) : ℕ := if a.2.1 = 1 then 60000 else 0
def rateC (a : Action) : ℕ :=
  (if a.1 = 2 then 10000 else 0) + (if a.2.1 = 2 then 10000 else 0) +
  1000 * a.2.2.val
def stay (a : Action) := 101000 - (rateA a + rateB a + rateC a)

def upA (x : State) : State := (x.1+1,x.2.1,x.2.2)
def upB (x : State) : State := (x.1,x.2.1+1,x.2.2)
def upC (x : State) : State := (x.1,x.2.1,x.2.2+1)
def downA (x : State) : State := (x.1-1,x.2.1,x.2.2)
def downB (x : State) : State := (x.1,x.2.1-1,x.2.2)
def downC (x : State) : State := (x.1,x.2.1,x.2.2-1)

/-- Arrival and service rates multiplied by continuation costs.
The implicit self transition accounts for unused capacity. -/
def weighted {R : Type} [Add R] [Mul R] [NatCast R] (f : State → R)
    (x : State) (a : Action) : R :=
  f (upA x) + f (upB x) + f (upC x) +
  ↑(rateA a) * f (downA x) + ↑(rateB a) * f (downB x) +
  ↑(rateC a) * f (downC x) + ↑(stay a) * f x

noncomputable section

/-- One undiscounted stage plus discounted continuation. Divide the
weighted sum by the uniformizing rate plus the discount rate. -/
def step (x : State) (a : Action) (f : State → ℝ) :=
  (cost x : ℝ) + weighted f x a / 111003

def horizon (π : Rule) : ℕ → State → ℝ
  | 0, _ => 0
  | n+1, x => step x (π x) (horizon π n)

def totals (π : Rule) (x : State) : Set ℝ := Set.range (fun n => horizon π n x)
def value (π : Rule) (x : State) := sSup (totals π x)

end
end Dedicated
