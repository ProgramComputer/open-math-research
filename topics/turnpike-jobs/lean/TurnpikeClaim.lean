import Mathlib.Basic.Real.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! Borst, Bruno, Coffman and Phillips. First conjecture in section 4.
There are n unstarted jobs. A job of positive age i has known residual
k+1-i and is recorded once as k-i in the multiset of old jobs. -/
noncomputable section
namespace Turnpike

abbrev Jobs := Multiset ℕ

def mark : ℕ → Jobs
  | 0 => 0
  | j+1 => {j}

def serve (D : Jobs) : Jobs := D.bind mark
def valid (k : ℕ) (D : Jobs) := ∀ j ∈ D, j < k

structure Action where
  tests : ℕ
  working : Jobs
  waiting : Jobs
deriving DecidableEq

def Legal (m n : ℕ) (D : Jobs) (a : Action) : Prop :=
  a.tests ≤ n ∧ a.working + a.waiting = D ∧
    a.tests + a.working.card = min m (n + D.card)

abbrev Policy := ℕ → Jobs → Action

def Allowed (m k : ℕ) (π : Policy) :=
  ∀ n D, valid k D → Legal m n D (π n D)

/-- Independently reveal each tested job. A short job is done, a long
job adds k units of known work. The decision precedes all these draws. -/
def batch (p : ℝ) (k : ℕ) : ℕ → (Jobs → ℝ) → ℝ
  | 0 => fun f => f 0
  | r+1 => fun f => p * batch p k r f + (1-p) * batch p k r (fun T => f (T + mark k))

abbrev Value := ℕ → Jobs → ℝ
def after (p : ℝ) (k : ℕ) (V : Value) (n : ℕ) (a : Action) : ℝ :=
  batch p k a.tests fun T => V (n-a.tests) (serve a.working + a.waiting + T)

def cost (p : ℝ) (k : ℕ) (π : Policy) : ℕ → Value
  | 0 => fun _ _ => 0
  | t+1 => fun n D => if n + D.card = 0 then 0 else
      1 + after p k (cost p k π t) n (π n D)

def weight (D : Jobs) := D.card + D.sum
def work (k n : ℕ) (D : Jobs) := (k+1)*n + weight D

def makespan (p : ℝ) (k : ℕ) (π : Policy) : Value :=
  fun n D => cost p k π (work k n D) n D

/-- The maximum work horizon suffices for any feasible policy. One policy
minimizes expected makespan from every state and starts m fresh jobs
at or above the cutoff. -/
def Claim : Prop :=
  ∀ m k : ℕ, 2 < m → 0 < k → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    (∀ σ, Allowed m k σ → ∀ n D, valid k D → ∀ t, work k n D ≤ t →
      cost p k σ t n D = makespan p k σ n D) ∧
    ∃ π, Allowed m k π ∧
      (∀ n D, valid k D → k*(m-1)+1 ≤ n → (π n D).tests = m) ∧
      ∀ σ, Allowed m k σ → ∀ n D, valid k D →
        makespan p k π n D ≤ makespan p k σ n D

end Turnpike
