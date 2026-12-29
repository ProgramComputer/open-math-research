import Mathlib.Basic.Real.Basic

/-! Hira, Ayesta, Righter and Verloop, Conjecture 1.
A counterexample in the infinite-backlog model with seven identical channels.
The first coordinate is the currently active channel. The other six are
listed in decreasing order of belief, carrying their identities with them. -/
noncomputable section
namespace Channels

structure State where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ

def p : ℝ := 999 / 1000
def q : ℝ := 999 / 1000
def μ : ℝ := 3 / 4
def T (u : ℝ) := (1 - p) * u + q * (1 - u)
def chance (x : State) := μ * x.a

def Prob (a : ℝ) : Prop := 1 - p ≤ a ∧ a ≤ q
def Legal (x : State) : Prop :=
  Prob x.a ∧ Prob x.b ∧ Prob x.c ∧ Prob x.d ∧ Prob x.e ∧ Prob x.f ∧ Prob x.g ∧
  x.b ≥ x.c ∧ x.c ≥ x.d ∧ x.d ≥ x.e ∧ x.e ≥ x.f ∧ x.f ≥ x.g

def First (x : State) : Prop :=
  x.a ≥ x.b ∧ x.a ≥ x.c ∧ x.a ≥ x.d ∧ x.a ≥ x.e ∧ x.a ≥ x.f ∧ x.a ≥ x.g

/-- Bayes update after a failure. No change of active channel is allowed.
The passive order reverses since 1-p-q is negative. -/
def failure (x : State) : State :=
  ⟨T ((1-μ)*x.a / (1-chance x)), T x.g, T x.f, T x.e, T x.d, T x.c, T x.b⟩

/-- Just after success, the former active channel has belief 1-p.
The other six pass through T before the next selection. -/
def ranked (x : State) : State :=
  ⟨T x.g, T x.f, T x.e, T x.d, T x.c, T x.b, 1-p⟩

def swap (x : State) : State := ⟨x.b,x.a,x.c,x.d,x.e,x.f,x.g⟩

/-- These policies suffice for a strict comparison. At a decision the rule
may choose the second rank (true) instead of the first. Its only argument
is the vector of beliefs. -/
abbrev Rule := State → Bool
def greedy : Rule := fun _ => false
def success (π : Rule) (x : State) :=
  if π (ranked x) then swap (ranked x) else ranked x

def total (π : Rule) : ℕ → State → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => chance x * (1 + total π n (success π x)) +
      (1 - chance x) * total π n (failure x)

def initial : State := ⟨1/2,1/2,1/2,1/2,1/2,1/2,1/2⟩

/-- Uniform average over every legal starting state, including all histories
of previous completions. The state records the first choice already made. -/
def Average (π : Rule) (z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ x, Legal x → ↑n * (z-ε) ≤ total π n x ∧ total π n x ≤ ↑n * (z+ε)

def Claim : Prop :=
  (0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 1 < p + q ∧ 0 < μ ∧ μ < 1) ∧
  Legal initial ∧ First initial ∧
  (∀ x, Legal x → 0 < chance x ∧ chance x < 1 ∧ Legal (failure x) ∧
    First (success greedy x) ∧ ∀ π, Legal (success π x)) ∧
  ∃ π : Rule, ∃ g h : ℝ, Average greedy g ∧ Average π h ∧ g < h

end Channels
end
