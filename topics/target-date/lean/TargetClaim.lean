import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Heinz et al., The Online Target Date Assignment Problem, §2.1,
the conjecture following Theorem 3. The competitive constant here
is uniform over positive common deferral times. -/
namespace TargetDate

structure Request where
  time : ℕ
  size : ℝ

def Input : List Request → ℕ → Prop
  | [], _ => True
  | q :: qs, a => a ≤ q.time ∧ 0 < q.size ∧ q.size ≤ 1 ∧ Input qs (q.time+1)

abbrev State := ℕ → List ℝ

/-- Exact repacking of all of a date's requests into k unit bins. -/
def Feasible (xs : List ℝ) (k : ℕ) : Prop :=
  ∃ bins : List (List ℝ), bins.length = k ∧ bins.flatten.Perm xs ∧
    ∀ b ∈ bins, b.sum ≤ 1

def Optimal (xs : List ℝ) (k : ℕ) : Prop :=
  Feasible xs k ∧ ∀ m, Feasible xs m → k ≤ m

def Cost (s : State) (c : ℕ) : Prop :=
  ∃ (D : Finset ℕ) (k : ℕ → ℕ), (∀ d, d ∈ D ↔ s d ≠ []) ∧
    (∀ d ∈ D, Optimal (s d) (k d)) ∧ ∑ d ∈ D, k d = c

def Fits (s : State) (x : ℝ) (d : ℕ) : Prop :=
  s d ≠ [] ∧ ∃ k, Optimal (s d) k ∧ Feasible (x :: s d) k

def Window (δ : ℕ) (q : Request) (d : ℕ) : Prop := q.time < d ∧ d ≤ q.time + δ

/-- Earliest available date of zero marginal cost, else the deadline. -/
def Choice (δ : ℕ) (s : State) (q : Request) (d : ℕ) : Prop :=
  (Fits s q.size d ∧ ∀ t, Window δ q t → Fits s q.size t → d ≤ t) ∨
    (d = q.time + δ ∧ ∀ t, Window δ q t → ¬ Fits s q.size t)

def put (s : State) (d : ℕ) (x : ℝ) : State := fun t => if t = d then x :: s t else s t

/-- The flag enforces PackFirstOrDelay. Otherwise any legal dates are allowed. -/
inductive Assign (δ : ℕ) (pfd : Bool) : List Request → State → State → Prop
  | nil (s : State) : Assign δ pfd [] s s
  | cons {q : Request} {qs : List Request} {s u : State} (d : ℕ)
      (valid : Window δ q d) (rule : pfd = true → Choice δ s q d)
      (tail : Assign δ pfd qs (put s d q.size) u) : Assign δ pfd (q :: qs) s u

def Claim : Prop :=
  ∀ c : ℝ, 0 ≤ c → c < 2 → ∃ (δ : ℕ) (qs : List Request) (s u : State) (p o : ℕ),
    0 < δ ∧ Input qs 0 ∧ Assign δ true qs (fun _ => []) s ∧
      Assign δ false qs (fun _ => []) u ∧ Cost s p ∧ Cost u o ∧
      0 < o ∧ c * (o : ℝ) < (p : ℝ)

end TargetDate
