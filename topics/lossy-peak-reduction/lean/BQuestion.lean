import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Online peak reduction with lossy storage

Johnson, Bar-Noy, Liu and Feng, *Energy peak shaving with local storage* (2011),
<https://doi.org/10.1016/j.suscom.2011.05.001>, abstract and conclusion.
The formulas follow the July 2 preprint, §§5–7, Table 3 and Figure 4.

Slots are zero-based. The battery is full at the start, with no terminal
condition. A slot's efficiency is available with its demand. Taking the
same efficiency in every slot gives the published model. Capacity limits
the stored energy after conversion. A reset at the current slot counts.
-/

noncomputable section
namespace Shaving
open Finset

structure Data where
  n : ℕ
  B : ℝ
  D : ℝ
  d : ℕ → ℝ
  r : ℕ → ℝ
  capacity : 0 ≤ B
  positive : 0 < D
  upper : ∀ i, i < n → d i ≤ D
  peak : ∃ i, i < n ∧ d i = D
  eff : ∀ i, i < n → 0 < r i ∧ r i ≤ 1

def harmonic (m : ℕ) := ∑ j ∈ range m, 1 / ((j : ℝ) + 1)

/-- Signed net withdrawal at demand minus request `z`. -/
def debit (r z : ℝ) : ℝ := max z (r * z)

def total (p : Data) (s t : ℕ) (u : ℝ) :=
  ∑ i ∈ Ico s t, debit (p.r i) (p.d i - u)

/-- Generalized average on [s,t). The proof checks existence and uniqueness. -/
def ga (p : Data) (s t : ℕ) : ℝ :=
  Classical.epsilon (fun u => total p s t u = p.B)

def worst (p : Data) (i : ℕ) :=
  sSup {u | ∃ s t, s < t ∧ t ≤ i+1 ∧ u = ga p s t}

inductive Rule | allIntervals | sinceFull

/-- Parameter `s` is the latest full start at or before `i`. -/
def target (p : Data) (a : Rule) (s i : ℕ) : ℝ :=
  match a with
  | .allIntervals => p.D - (p.D - worst p i) / harmonic p.n
  | .sinceFull => p.D - (p.D - ga p s (i+1)) / harmonic (p.n - s)

/-- With `floorZero`, the site cannot export energy to the grid. -/
def floorAt (floorZero : Bool) (u : ℝ) := if floorZero then max 0 u else u

/-- State at the start of slot `i`. The first coordinate stores usable
energy. We leave underflow unclipped, so a negative state would be a failure. -/
def state (p : Data) (a : Rule) (floorZero : Bool) : ℕ → ℝ × ℕ
  | 0 => (p.B, 0)
  | i+1 =>
    let (b,s) := state p a floorZero i
    let q := floorAt floorZero (target p a s i)
    let u := min p.B (b - debit (p.r i) (p.d i - q))
    (u, if u = p.B then i+1 else s)

/-- Buy at the target, trimming purchases that would overfill storage.
If the target is impossible, the correction raises it to meet demand. -/
def buy (p : Data) (a : Rule) (floorZero : Bool) (i : ℕ) :=
  let (b,s) := state p a floorZero i
  floorAt floorZero (max (p.d i - b)
    (min (target p a s i) (p.d i + (p.B - b) / p.r i)))

/-- Even a comparator that can discard energy is allowed. -/
def Feasible (p : Data) (floorZero : Bool) (q b : ℕ → ℝ) : Prop :=
  b 0 = p.B ∧ (∀ i, i ≤ p.n → 0 ≤ b i ∧ b i ≤ p.B) ∧
  ∀ i, i < p.n → (floorZero = true → 0 ≤ q i) ∧
    b (i+1) ≤ b i - debit (p.r i) (p.d i - q i)

/-- Bound each actual request against every feasible offline peak.
Taking the maximum online and the minimum offline gives the stated ratio. -/
def HarmonicGuarantee : Prop :=
  (∀ (p : Data) (s t : ℕ), s < t → t ≤ p.n →
    (∀ u, total p s t u = p.B ↔ u = ga p s t)) ∧
  ∀ (p : Data) (a : Rule) (z : Bool),
    Feasible p z (buy p a z) (fun i => (state p a z i).1) ∧
    (∀ i, i < p.n → (state p a z (i+1)).1 =
      min p.B ((state p a z i).1 - debit (p.r i) (p.d i - buy p a z i))) ∧
    ∀ (q b : ℕ → ℝ) (R : ℝ), Feasible p z q b →
      (∀ j, j < p.n → q j ≤ R) →
      ∀ i, i < p.n → p.D - R ≤ harmonic p.n * (p.D - buy p a z i)

end Shaving
