/-! Van Oyen and Teneketzis (1994), §2, objective (2.2). The
undiscounted delay model. Each switch commits the server for setup
and service, throughout which all jobs incur their holding rates. -/

namespace Delay

inductive Node where
  | A | C | B | D
  deriving DecidableEq
open Node

structure State where
  a : Nat
  c : Nat
  b : Nat
  d : Nat
  last : Option Node

def start : State := ⟨3,1,1,0,none⟩

def lengthAt (s : State) : Node → Nat
  | A => s.a
  | C => s.c
  | B => s.b
  | D => s.d

def serve (s : State) : Node → State
  | A => ⟨s.a-1,s.c+1,s.b,s.d,some A⟩
  | C => ⟨s.a,s.c-1,s.b+1,s.d,some C⟩
  | B => ⟨s.a,s.c,s.b-1,s.d+1,some B⟩
  | D => ⟨s.a,s.c,s.b,s.d-1,some D⟩

def feasible : State → List Node → Prop
  | s, [] => s.a = 0 ∧ s.c = 0 ∧ s.b = 0 ∧ s.d = 0
  | s, j::w => 0 < lengthAt s j ∧ feasible (serve s j) w

def service : Node → Nat
  | A | C => 3
  | B | D => 2

def setup : Node → Nat
  | A | D => 2
  | C => 1
  | B => 4

def charge (s : State) (j : Node) : Nat :=
  (service j + if s.last = some j then 0 else setup j) * (2*s.a + 3*s.c + s.b + 5*s.d)

def cost : State → List Node → Nat
  | _, [] => 0
  | s, j::w => charge s j + cost (serve s j) w

def winner : List Node := [C,B,B,D,D,A,A,C,C,A,C,B,D,B,D,B,D]

def follows (π : State → Node) : State → List Node → Prop
  | _, [] => True
  | s, j::w => π s = j ∧ follows π (serve s j) w

def upward (π : State → Node) : Prop :=
  ∀ (s t : State) (j : Node), s.last = t.last → s.last ≠ some j →
    0 < lengthAt s j → lengthAt s j < lengthAt t j →
    (∀ i, i ≠ j → lengthAt s i = lengthAt t i) →
    π s = j → π t = j

def Claim : Prop :=
  feasible start winner ∧ cost start winner = 447 ∧
  (∀ w, feasible start w → w ≠ winner → 448 ≤ cost start w) ∧
  ¬ ∃ (π : State → Node) (w : List Node), upward π ∧ feasible start w ∧
    follows π start w ∧ ∀ v, feasible start v → cost start w ≤ cost start v

end Delay
