import PriorityClaim

namespace Dedicated

def small (x : State) : Prop := x.1 < 2 ∧ x.2.1 < 2 ∧ x.2.2 < 2

instance (x : State) : Decidable (small x) := by unfold small; infer_instance

/-- Clearing cost in units of 1/7000 on the eight binary states. -/
def center (x : State) : ℕ :=
  1400 * x.1 + 1000 * x.2.1 + 10500 * x.2.2 + if x = start then 700 else 0

/-- Round a negative lower bound up to zero at the origin. -/
def lo (x : State) := if small x then center x - 7 else 0
def cap (x : State) := 7000 * cost x + 35
def hi (x : State) := if small x then center x + 35 else cap x

def idle : Action := (0,0,0)

def witness (x : State) : Action :=
  if small x then
    if x.2.2 = 1 then
      if x.2.1 = 1 then (2,1,0) else
      if x.1 = 1 then (1,2,0) else (2,0,0)
    else (if x.1 = 1 then 1 else 0, if x.2.1 = 1 then 1 else 0, 0)
  else idle

/-- Cost numerator with denominator 70000000 after one step. -/
def num (x : State) (a : Action) (w : State → ℕ) :=
  70000000 * cost x + weighted w x a

theorem rates (a : Action) :
    rateA a + rateB a + rateC a + stay a + 3 = 101003 := by
  unfold stay rateA rateB rateC
  split_ifs <;> grind

def bounds (x : State) : Prop :=
  legal x (witness x) ∧ hi x ≤ cap x ∧ lo x ≤ 14000 ∧
  num x (witness x) hi ≤ 111003 * hi x ∧
  ∀ i j : Fin 3, ∀ k : Fin 2, legal x (i,j,k) →
    111003 * lo x ≤ num x (i,j,k) lo

instance (x : State) : Decidable (bounds x) := by unfold bounds; infer_instance

set_option maxHeartbeats 800000 in
theorem cube (x : State) (h : small x) : bounds x := by
  have cert : ∀ a b c : Fin 2, bounds (a.val,b.val,c.val) := by
    decide +kernel
  exact cert ⟨x.1,h.1⟩ ⟨x.2.1,h.2.1⟩ ⟨x.2.2,h.2.2⟩

theorem first_lower (a : Action) (h : legal start a) (ha : a.1 = 1) :
    1525693000 ≤ num start a lo := by
  have cert : ∀ j : Fin 3, ∀ k : Fin 2, legal start (1,j,k) →
      1525693000 ≤ num start (1,j,k) lo := by decide +kernel
  obtain ⟨i,j,k⟩ := a
  change i = 1 at ha
  subst i
  exact cert j k h

end Dedicated
