import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Chong, Henderson and Lewis, Sections 3 and 5.2. Count service rates in
units of the common rate. A policy gives the decision in each state at
each epoch. As in Section 3, acceptance routes to B first. -/

noncomputable section
namespace Routing

abbrev Table := ℕ → ℕ → ℝ
abbrev Rule := ℕ → ℕ → Bool
abbrev Policy := ℕ → Rule

structure System where
  a : ℕ
  b : ℕ
  h : ℝ
  l : ℝ
  P : ℝ
  q : ℝ
  r : ℝ
  h0 : 0 ≤ h
  l0 : 0 ≤ l
  q0 : 0 ≤ q
  qr : q < r
  rp : r ≤ P
  active : 0 < h + l + a + b

namespace System
variable (M : System)

def rate := M.h + M.l + M.a + M.b

def valid (i j : ℕ) : Prop := i ≤ M.a ∧ j ≤ M.b

def high (v : Table) (i j : ℕ) :=
  if i < M.a then M.P + v (i+1) j
  else if j < M.b then M.q + v i (j+1)
  else v i j

def low (v : Table) (u : Bool) (i j : ℕ) :=
  if u then
    if j < M.b then M.r + v i (j+1)
    else if i < M.a then M.r + v (i+1) j
    else v i j
  else v i j

def threshold (t : ℕ) : Policy := fun _ i j =>
  decide (j < M.b ∨ (j = M.b ∧ i < t))

def step (p : Rule) (v : Table) (i j : ℕ) : ℝ :=
  (M.h * M.high v i j + M.l * M.low v (p i j) i j +
    i * v (i-1) j + j * v i (j-1) +
    ((M.a:ℝ)+M.b-i-j) * v i j) / M.rate

/-- Truncate after n epochs, including zero epochs. -/
def total (M : System) (p : Policy) (α : ℝ) : ℕ → Table
  | 0 => fun _ _ => 0
  | n+1 => M.step (p 0)
      (fun i j => α * M.total (fun k => p (k+1)) α n i j)

def score (p : Policy) (α : ℝ) (n i j : ℕ) : ℝ :=
  if α = 1 then M.total p α n i j / n else M.total p α n i j

/-- The threshold rule attains a limit. All policies, including those
without a limiting average, satisfy the uniform asymptotic upper bound. -/
def optimal (t : ℕ) (α : ℝ) : Prop :=
  ∀ i j, M.valid i j → ∃ v : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    v - ε ≤ M.score (M.threshold t) α n i j ∧
    ∀ p : Policy, M.score p α n i j ≤ v + ε

end System

/-- For each discount factor and for long-run average (encoded by one),
some initial interval of busy A counts is optimal at full B. -/
def Claim : Prop :=
  ∀ (M : System) (α : ℝ), 0 ≤ α → α ≤ 1 →
    ∃ t ≤ M.a, M.optimal t α

end Routing
end
