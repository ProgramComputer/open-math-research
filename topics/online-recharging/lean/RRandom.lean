import RQuestion

/-!
# Expected peak performance under randomized purchases

A lottery may have infinitely many outcomes and its law may depend on
the demand path. Only the mean action at a slot must agree on inputs
sharing the observed prefix. Equality of action laws implies this
condition for ordinary expectations. We evaluate the expected peak
separately on each fixed input.
-/

noncomputable section
namespace Recharge

/-- A positive normalized linear mean on a vector space of integrable
real functions. No condition is imposed on values outside this space. -/
structure Mean (Ω : Type) where
  integrable : (Ω → ℝ) → Prop
  expect : (Ω → ℝ) → ℝ
  const (a : ℝ) :
    integrable (fun _ => a) ∧ expect (fun _ => a) = a
  add {X Y : Ω → ℝ} : integrable X → integrable Y →
    integrable (fun w => X w + Y w) ∧
    expect (fun w => X w + Y w) = expect X + expect Y
  scale (a : ℝ) {X : Ω → ℝ} : integrable X →
    integrable (fun w => a * X w) ∧ expect (fun w => a * X w) = a * expect X
  mono {X Y : Ω → ℝ} : integrable X → integrable Y →
    (∀ w, X w ≤ Y w) → expect X ≤ expect Y

/-- Random purchases on one fixed input. -/
structure Lottery where
  Ω : Type
  law : Mean Ω
  buy : Ω → Path

def Lottery.average (L : Lottery) : Path :=
  fun i => L.law.expect (fun w => L.buy w i)

def Lottery.expectedPeak (L : Lottery) (n : ℕ) : ℝ :=
  L.law.expect (fun w => peak (L.buy w) n)

/-- Feasibility is imposed on the original sample paths. The storage
witness in 'Feasible' need not satisfy any integrability assumption. -/
def Lottery.Valid (L : Lottery) (p : Box) (d : Path) : Prop :=
  (∀ w, Feasible p d (L.buy w)) ∧
  (∀ i, i < p.n → L.law.integrable (fun w => L.buy w i)) ∧
  L.law.integrable (fun w => peak (L.buy w) p.n)

def RandomPerforms (p : Box) (g : Goal) (c : ℝ) (A : Path → Lottery) (d : Path) : Prop :=
  (A d).Valid p d ∧ Bound g c (peak d p.n) (optimum p d) ((A d).expectedPeak p.n)

/-- This relaxes online causality to equality of current mean purchases
after indistinguishable prefixes. Every causal randomized policy with
integrable purchases satisfies this consistency requirement. -/
def RandomPossible (p : Box) (g : Goal) (c : ℝ) : Prop :=
  ∃ A : Path → Lottery, 1 ≤ c ∧ Causal p (fun d => (A d).average) ∧
    ∀ d, Allowed p d → RandomPerforms p g c A d

/-- Restrict the performance tests to the least completions of one path. -/
def RandomChain (p : Box) (g : Goal) (d : Path) (c : ℝ) : Prop :=
  1 ≤ c ∧ ∃ A : Path → Lottery, Causal p (fun e => (A e).average) ∧
    ∀ i, i < p.n → RandomPerforms p g c A (finish p d i)

/-- Taking mean purchases preserves feasibility and never increases the
expected peak. Random and deterministic guarantees coincide both on the
whole box and on every chain of least completions. -/
def RandomComparison : Prop :=
  (∀ (p : Box) (d : Path) (L : Lottery), L.Valid p d →
    Feasible p d L.average ∧ peak L.average p.n ≤ L.expectedPeak p.n) ∧
  ∀ (p : Box) (g : Goal) (c : ℝ),
    (RandomPossible p g c ↔ Possible p g c) ∧
    ∀ d, RandomChain p g d c ↔ Chain p g d c

end Recharge
