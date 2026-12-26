import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Peak minimization and peak reduction with recharging

Open directions in Mo, Lin, Chen and Qin, arXiv:2103.00005v3 §6.4 and
arXiv:2105.04728v1 p.10. The two questions do not specify a recharge
equation. We take full initial usable capacity and slotwise efficiencies
and rate limits. Negative net demands and curtailment are allowed.
Only observations through the current slot are available.
-/
noncomputable section
namespace Recharge

abbrev Path := ℕ → ℝ

structure Box where
  n : ℕ
  B : ℝ
  lo : Path
  hi : Path
  r : Path
  charge : Path
  release : Path
  horizon : 0 < n
  capacity : 0 ≤ B
  bounds : ∀ i, i < n → lo i ≤ hi i
  eff : ∀ i, i < n → 0 < r i ∧ r i ≤ 1
  rates : ∀ i, i < n → 0 ≤ charge i ∧ 0 ≤ release i

def Allowed (p : Box) (d : Path) : Prop :=
  ∀ i, i < p.n → p.lo i ≤ d i ∧ d i ≤ p.hi i

def debit (p : Box) (i : ℕ) (x : ℝ) : ℝ :=
  max (max x (p.r i * x)) (-p.charge i)

/-- Both online and offline use the same constraints. The next charge may
be less than the energy available, allowing overflow or discard. -/
def Feasible (p : Box) (d q : Path) : Prop :=
  ∃ b : Path, b 0 = p.B ∧ (∀ i, i ≤ p.n → 0 ≤ b i ∧ b i ≤ p.B) ∧
    ∀ i, i < p.n → 0 ≤ q i ∧ d i - q i ≤ p.release i ∧
      b (i+1) ≤ b i - debit p i (d i - q i)

/-- The nonnegative peak in the first m slots. -/
def peak (d : Path) : ℕ → ℝ
  | 0 => 0
  | m+1 => max (peak d m) (d m)

def optimum (p : Box) (d : Path) : ℝ :=
  sInf {v | ∃ q : Path, Feasible p d q ∧ peak q p.n ≤ v}

inductive Goal | cost | saving

/-- These are the unaltered multiplicative comparisons, also at zero. -/
def Bound (g : Goal) (c D V R : ℝ) : Prop :=
  match g with
  | .cost => R ≤ c * V
  | .saving => D - V ≤ c * (D - R)

def Causal (p : Box) (A : Path → Path) : Prop :=
  ∀ d e, Allowed p d → Allowed p e → ∀ i, i < p.n →
    (∀ j, j ≤ i → d j = e j) → A d i = A e i

def Performs (p : Box) (g : Goal) (c : ℝ) (A : Path → Path) (d : Path) : Prop :=
  Feasible p d (A d) ∧ Bound g c (peak d p.n) (optimum p d) (peak (A d) p.n)

def Wins (p : Box) (g : Goal) (c : ℝ) (A : Path → Path) : Prop :=
  1 ≤ c ∧ Causal p A ∧ ∀ d, Allowed p d → Performs p g c A d

def Possible (p : Box) (g : Goal) (c : ℝ) : Prop := ∃ A, Wins p g c A

def finish (p : Box) (d : Path) (i : ℕ) : Path :=
  fun j => if j ≤ i then d j else p.lo j

def Chain (p : Box) (g : Goal) (d : Path) (c : ℝ) : Prop :=
  1 ≤ c ∧ ∃ A, Causal p A ∧ ∀ i, i < p.n → Performs p g c A (finish p d i)

def cap (g : Goal) (c D V : ℝ) : ℝ :=
  match g with
  | .cost => c * V
  | .saving => D - (D - V) / c

def policy (p : Box) (g : Goal) (c : ℝ) (d : Path) (i : ℕ) : ℝ :=
  let e := finish p d i
  cap g c (peak e p.n) (optimum p e)

/-- One profile and its least completions suffice for the lower bound.
The policy works at every achievable factor. -/
def OnlineOptimum : Prop :=
  ∀ (p : Box) (g : Goal),
    (∀ c, Possible p g c ↔ Wins p g c (policy p g c)) ∧
    ∃ v d, Allowed p d ∧ v ≤ (p.n : ℝ) ∧
      Wins p g v (policy p g v) ∧ IsLeast {c | Possible p g c} v ∧
      ∀ c, Possible p g c ↔ Chain p g d c

/-- No uniform smaller factor works, even with every slot lossless. -/
def Sharp : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ g : Goal, ∃ p : Box,
    p.n = n ∧ (∀ i, p.r i = 1 ∧ p.charge i = p.B ∧ p.release i = p.B) ∧
    IsLeast {c | Possible p g c} (n : ℝ)

end Recharge
