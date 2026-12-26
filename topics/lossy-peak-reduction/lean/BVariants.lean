import BQuestion

/-!
# Two alternative readings of the storage rules

We keep the targets of Table 3. The alternatives concern (i) whether
capacity limits the gross input or the usable energy after conversion,
and (ii) whether the latest full start may be the current slot.
These examples use the shortage correction described in the prose.
All indices start at zero.
-/

noncomputable section
namespace Shaving

inductive Variant
  /-- Limit input before applying efficiency. Count the current full start. -/
  | gross
  /-- Limit stored energy after conversion. Use only strictly earlier full starts. -/
  | earlier

namespace Variant

/-- Buy as close to the planned target as possible. The left side of the
maximum buys any shortfall. The right side limits the quantity charged. -/
def request (v : Variant) (p : Data) (a : Rule) (z : Bool) (i : ℕ)
    (b : ℝ) (s : ℕ) : ℝ :=
  let room := match v with
    | .gross => p.B - b
    | .earlier => (p.B - b) / p.r i
  floorAt z (max (p.d i - b) (min (target p a s i) (p.d i + room)))

/-- At the start of slot i, store the usable energy and the index of
the latest eligible full start, defaulting to zero. For the strict rule,
start i first becomes eligible when computing the index for i+1. -/
def run (v : Variant) (p : Data) (a : Rule) (z : Bool) : ℕ → ℝ × ℕ
  | 0 => (p.B, 0)
  | i+1 =>
    let (b,s) := run v p a z i
    let q := request v p a z i b s
    let u := min p.B (b - debit (p.r i) (p.d i - q))
    (u, match v with
      | .gross => if u = p.B then i+1 else s
      | .earlier => if b = p.B then i else s)

def purchase (v : Variant) (p : Data) (a : Rule) (z : Bool) (i : ℕ) : ℝ :=
  let (b,s) := run v p a z i
  request v p a z i b s

/-- Every demand is strictly positive. The comparator never charges and
buys at most R, below the demand peak. Under either export convention,
the algorithm operates feasibly, buys the entire peak at the last slot,
and violates every finite competitive factor against this comparator. -/
def Failure (v : Variant) (p : Data) (a : Rule) (q b : ℕ → ℝ) (R : ℝ) : Prop :=
  R < p.D ∧
  (∀ i, i < p.n → 0 < p.d i ∧ 0 ≤ q i ∧ q i ≤ p.d i ∧ q i ≤ R ∧
    b (i+1) = b i - (p.d i - q i)) ∧
  ∀ z : Bool, Feasible p z q b ∧
    Feasible p z (purchase v p a z) (fun i => (run v p a z i).1) ∧
    (∀ i, i < p.n → 0 ≤ purchase v p a z i ∧ purchase v p a z i ≤ p.D) ∧
    purchase v p a z (p.n - 1) = p.D ∧
    ∀ C : ℝ, C * (p.D - purchase v p a z (p.n - 1)) < p.D - R

def six : Data where
  n := 6
  B := 245
  D := 2700
  d := fun
    | 1 => 5
    | 3 => 265
    | 4 => 2674
    | _ => 2700
  r := fun _ => 1/10
  capacity := by norm_num
  positive := by norm_num
  upper := by intro i _; split <;> norm_num
  peak := ⟨0, by decide, rfl⟩
  eff := by intro _ _; norm_num

def sixBuy : ℕ → ℝ
  | 1 => 5
  | 3 => 265
  | _ => 2650

def sixLevel : ℕ → ℝ
  | 0 => 245
  | 1 | 2 => 195
  | 3 | 4 => 145
  | 5 => 121
  | _ => 71

def three : Data where
  n := 3
  B := 2
  D := 8
  d := fun
    | 0 => 1
    | _ => 8
  r := fun _ => 1/2
  capacity := by norm_num
  positive := by norm_num
  upper := by intro i _; split <;> norm_num
  peak := ⟨1, by decide, rfl⟩
  eff := by intro _ _; norm_num

def threeBuy : ℕ → ℝ
  | 0 => 1
  | _ => 7

def threeLevel : ℕ → ℝ
  | 0 | 1 => 2
  | 2 => 1
  | _ => 0

end Variant

open Variant in
def AlternativeFailures : Prop :=
  (∀ a : Rule, Failure .gross six a sixBuy sixLevel 2650) ∧
  Failure .earlier three .sinceFull threeBuy threeLevel 7

end Shaving
