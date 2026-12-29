import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/-! Jobs in each triple arrive in order A, B, C. An allocation occupies its
whole processor set on a half-open time interval. All jobs are available at
zero. A schedule has one triple per natural number, read up to a finite cutoff. -/
namespace ECT
noncomputable section

inductive Kind
  | A | B | C

open Kind

def load (n : ℕ) : Kind → ℝ
  | A => (21*(n : ℝ))^2
  | B => (17*(n : ℝ))^2
  | C => (25*(n : ℝ))^2

structure Slot where
  start : ℝ
  cpu : Finset ℕ

def Slot.width (u : Slot) : ℝ := u.cpu.card

def Slot.valid (n : ℕ) (u : Slot) : Prop :=
  0 ≤ u.start ∧ u.cpu.Nonempty ∧ u.cpu ⊆ Finset.range (25*n)

def Slot.finish (u : Slot) (n : ℕ) (j : Kind) : ℝ :=
  u.start + load n j / u.width + (u.width - 1)

def Apart (n : ℕ) (i : Kind) (u : Slot) (j : Kind) (v : Slot) : Prop :=
  u.finish n i ≤ v.start ∨ v.finish n j ≤ u.start ∨ Disjoint u.cpu v.cpu

abbrev Plan := ℕ → Kind → Slot

def Fits (n : ℕ) (s : Plan) (i : ℕ) (j : Kind) (v : Slot) : Prop :=
  v.valid n ∧ (∀ h < i, ∀ k, Apart n k (s h k) j v) ∧
    (j ≠ A → Apart n A (s i A) j v) ∧
    (j = C → Apart n B (s i B) j v)

def Feasible (n l : ℕ) (s : Plan) : Prop :=
  ∀ i < l, ∀ j, Fits n s i j (s i j)

def Greedy (n l : ℕ) (s : Plan) : Prop :=
  Feasible n l s ∧ ∀ i < l, ∀ j v, Fits n s i j v →
    (s i j).finish n j ≤ v.finish n j

def By (n l : ℕ) (s : Plan) (d : ℝ) : Prop :=
  ∀ i < l, ∀ j, (s i j).finish n j ≤ d

def Makespan (n l : ℕ) (s : Plan) (d : ℝ) : Prop :=
  By n l s d ∧ ∃ i < l, ∃ j, (s i j).finish n j = d

end
end ECT
