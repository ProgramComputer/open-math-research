import DelayClaim
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Van Oyen and Teneketzis (1994), §2 and §3.2. Deterministic unit
service on a tandem A → C → B → exit. The state records the last queue,
or none before the first setup. The cost is the discounted sum of entry
fees and integrated holding charges, including the job in service. -/

namespace Forest
inductive Node where
  | A | C | B
  deriving DecidableEq
open Node

structure State where
  a : ℕ
  c : ℕ
  b : ℕ
  last : Option Node
  deriving DecidableEq

def start : State := ⟨3,1,1,none⟩

def lengthAt (s : State) : Node → ℕ
  | A => s.a
  | C => s.c
  | B => s.b

def serve (s : State) : Node → State
  | A => ⟨s.a-1,s.c+1,s.b,some A⟩
  | C => ⟨s.a,s.c-1,s.b+1,some C⟩
  | B => ⟨s.a,s.c,s.b-1,some B⟩

def feasible : State → List Node → Prop
  | s, [] => s.a = 0 ∧ s.c = 0 ∧ s.b = 0
  | s, j::w => 0 < lengthAt s j ∧ feasible (serve s j) w

def fee (s : State) (j : Node) : ℕ :=
  if s.last = some j then 0 else if j = B then 13 else 1

def load (s : State) : ℕ := s.a + 23*s.c + s.b

noncomputable section

def rate : ℝ := Real.log 2

/-- The holding rates are twice the discount rate times (1,23,1).
Within a service interval the queue lengths are constant. -/
def holding (s : State) : ℝ :=
  ∫ t in (0:ℝ)..1, Real.exp (-rate * t) * (2*rate*(load s:ℝ))

def cost : State → List Node → ℝ
  | _, [] => 0
  | s, j::w => (fee s j:ℝ) + holding s + Real.exp (-rate) * cost (serve s j) w

end

def winner : List Node := [C,B,B,A,C,A,C,A,C,B,B,B]

def follows (π : State → Node) : State → List Node → Prop
  | _, [] => True
  | s, j::w => π s = j ∧ follows π (serve s j) w

/-- A necessary condition for a policy with upward switching thresholds.
Fix the server location and every queue other than the destination. -/
def upward (π : State → Node) : Prop :=
  ∀ (s t : State) (j : Node), s.last = t.last → s.last ≠ some j →
    0 < lengthAt s j → lengthAt s j < lengthAt t j →
    (∀ i, i ≠ j → lengthAt s i = lengthAt t i) →
    π s = j → π t = j

def FeeClaim : Prop :=
  0 < rate ∧ feasible start winner ∧ cost start winner = 83605/2048 ∧
  (∀ w, feasible start w → w ≠ winner → 83606/2048 ≤ cost start w) ∧
  ¬ ∃ (π : State → Node) (w : List Node), upward π ∧ feasible start w ∧
    follows π start w ∧ ∀ v, feasible start v → cost start w ≤ cost start v

/-- A forced reversal for each objective, under one fixed start per objective. -/
def Claim : Prop := FeeClaim ∧ Delay.Claim

end Forest
