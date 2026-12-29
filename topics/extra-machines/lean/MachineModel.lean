import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod

/-! Finite inputs, online histories and uninterrupted unit-speed service.
The pair used for a job name carries no scheduling constraints. -/

noncomputable section
namespace Extra

abbrev Idx := ℕ × ℕ
abbrev Start := Idx → ℝ

structure Input where
  jobs : Finset Idx
  rel : Idx → ℝ
  len : Idx → ℝ

def size : ℕ → ℕ
  | 0 => 1
  | k + 1 => 256 * size k ^ 5

def dur (a : ℕ) : ℝ := 1 / (a : ℝ)^2

namespace Input

def legal (x : Input) (n : ℕ) : Prop :=
  x.jobs.card = n ∧
  (∀ j ∈ x.jobs, 0 ≤ x.rel j ∧ 0 < x.len j ∧ dur n ≤ x.len j ∧ x.len j ≤ dur 256) ∧
  (∃ j ∈ x.jobs, x.len j = dur n) ∧ (∃ j ∈ x.jobs, x.len j = dur 256)

def serial (x : Input) (s : Start) : Prop :=
  (∀ j ∈ x.jobs, x.rel j ≤ s j) ∧
  ∀ j ∈ x.jobs, ∀ k ∈ x.jobs, j ≠ k →
    s j + x.len j ≤ s k ∨ s k + x.len k ≤ s j

def feasible (x : Input) (m : ℕ) (s : Start) : Prop :=
  (∀ j ∈ x.jobs, x.rel j ≤ s j) ∧
  ∀ (t : ℝ) (b : Finset Idx), b ⊆ x.jobs →
    (∀ j ∈ b, s j ≤ t ∧ t < s j + x.len j) → b.card ≤ m

def total (x : Input) (s : Start) : ℝ := ∑ j ∈ x.jobs, (s j + x.len j)

def agrees (x y : Input) (t : ℝ) : Prop :=
  (∀ j, (j ∈ x.jobs ∧ x.rel j < t) ↔ (j ∈ y.jobs ∧ y.rel j < t)) ∧
  ∀ j ∈ x.jobs, x.rel j < t → x.rel j = y.rel j ∧ x.len j = y.len j

end Input

/-- The policy sees the job count and the two extreme processing times.
There is no restriction on idling or on computations between arrivals. -/
structure Policy (m n : ℕ) where
  run : Input → Start
  ok : ∀ x : Input, x.legal n → x.feasible m (run x)
  past : ∀ x y : Input, x.legal n → y.legal n → ∀ t, x.agrees y t →
    ∀ j ∈ x.jobs, run x j < t → run y j = run x j

end Extra
end
