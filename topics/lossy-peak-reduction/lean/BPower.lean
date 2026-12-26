import BQuestion

/-!
# Charging and discharging limits

This is a separate extension of the two policies. Each slot has a
marginal conversion law and a maximum discharge. The law maps demand
minus purchase to net withdrawal. Excess input can be curtailed.
No future slot data enter the rule apart from the known maximum and horizon.
-/

noncomputable section
namespace Shaving.Power
open Finset

/-- The identity on deficits supplies a supporting line everywhere.
A surplus can have a different supporting line, including a flat one. -/
def Supported (f : ℝ → ℝ) : Prop :=
  (∀ x, x ≤ f x) ∧ (∀ x, 0 ≤ x → f x = x) ∧
  ∀ x, x < 0 → ∃ w c : ℝ, (0 ≤ w ∧ w ≤ 1) ∧ 0 ≤ c ∧
    f x = w*x-c ∧ ∀ y, w*y-c ≤ f y

/-- Limit the energy added to storage to `u` per slot. -/
def capped (r u x : ℝ) : ℝ := max (debit r x) (-u)

/-- `p.r` is used in the constant marginal efficiency example below.
An arbitrary supported law replaces it entirely. -/
structure Device extends Data where
  f : ℕ → ℝ → ℝ
  limit : ℕ → ℝ
  law : ∀ i, i < n → Supported (f i)
  rating : ∀ i, i < n → 0 ≤ limit i

def load (p : Device) (s t : ℕ) (v : ℝ) :=
  ∑ j ∈ Ico s t, p.f j (p.d j-v)

/-- Choose the least threshold, including on a flat segment. -/
def threshold (p : Device) (s t : ℕ) : ℝ :=
  sInf {v | load p s t v ≤ p.B}

def envelope (p : Device) (i : ℕ) :=
  sSup {v | ∃ s t, s < t ∧ t ≤ i+1 ∧ v = threshold p s t}

def suggested (p : Device) (a : Rule) (s i : ℕ) : ℝ :=
  match a with
  | .allIntervals => p.D - (p.D - envelope p i) / harmonic p.n
  | .sinceFull => p.D - (p.D - threshold p s (i+1)) / harmonic (p.n - s)

def draw (p : Device) (a : Rule) (s i : ℕ) : ℝ :=
  max 0 (max (p.d i - p.limit i) (suggested p a s i))

def run (p : Device) (a : Rule) : ℕ → ℝ × ℕ
  | 0 => (p.B, 0)
  | i+1 =>
    let (b,s) := run p a i
    let u := min p.B (b - p.f i (p.d i - draw p a s i))
    (u, if u = p.B then i+1 else s)

def requests (p : Device) (a : Rule) (i : ℕ) := draw p a (run p a i).2 i

def Admissible (p : Device) (q b : ℕ → ℝ) : Prop :=
  b 0 = p.B ∧ (∀ i, i ≤ p.n → 0 ≤ b i ∧ b i ≤ p.B) ∧
  ∀ i, i < p.n → 0 ≤ q i ∧ p.d i - q i ≤ p.limit i ∧
    b (i+1) ≤ b i - p.f i (p.d i - q i)

def PowerGuarantee : Prop :=
  (∀ r u, 0 < r → r ≤ 1 → 0 ≤ u → Supported (capped r u)) ∧
  ∀ (p : Device) (a : Rule),
    Admissible p (requests p a) (fun i => (run p a i).1) ∧
    ∀ (q b : ℕ → ℝ) (R : ℝ), Admissible p q b →
      (∀ j, j < p.n → q j ≤ R) →
      ∀ i, i < p.n → p.D - R ≤ harmonic p.n * (p.D - requests p a i)

end Shaving.Power
