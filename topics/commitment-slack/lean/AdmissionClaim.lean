import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Deterministic online load maximization at unit slack

Independent target for Jamalabadi, C. Schwiegelshohn and U. Schwiegelshohn,
*Commitment and Slack for Online Load Maximization*, SPAA 2020, §§1–3,
doi:10.1145/3350755.3400271. See comparison.md for the unit-slack specialization.
-/

namespace AdmissionClaim

noncomputable section

structure Job where
  r : ℝ
  p : ℝ
  d : ℝ

/-- Submission order breaks ties at equal release times. -/
def Legal (xs : List Job) : Prop :=
  (∀ j ∈ xs, 0 ≤ j.r ∧ 0 < j.p ∧ j.r + 2 * j.p ≤ j.d) ∧
    xs.Pairwise (fun i j => i.r ≤ j.r)

structure Placement (m : ℕ) where
  machine : Fin m
  start : ℝ

/-- Each occurrence has one decision. The value none denotes rejection. -/
abbrev Entry (m : ℕ) := Job × Option (Placement m)
abbrev Schedule (m : ℕ) := List (Entry m)

variable {m : ℕ}

/-- An accepted job runs without interruption on the chosen machine. -/
def Fits (e : Entry m) : Prop :=
  match e.2 with
  | none => True
  | some a => e.1.r ≤ a.start ∧ a.start + e.1.p ≤ e.1.d

/-- On one machine either job may run first. Intervals may touch. -/
def Compatible (e f : Entry m) : Prop :=
  match e.2, f.2 with
  | some a, some b =>
    a.machine = b.machine →
      a.start + e.1.p ≤ b.start ∨ b.start + f.1.p ≤ a.start
  | _, _ => True

def Feasible (xs : List Job) (s : Schedule m) : Prop :=
  s.map Prod.fst = xs ∧ (∀ e ∈ s, Fits e) ∧ s.Pairwise Compatible

def value (e : Entry m) : ℝ :=
  match e.2 with
  | none => 0
  | some _ => e.1.p

def load (s : Schedule m) : ℝ := (s.map value).sum

/-- Every legal continuation preserves all earlier decisions, including
the machine and exact start time. The suffix can contain equal-time arrivals. -/
structure Algorithm (m : ℕ) where
  run : List Job → Schedule m
  feasible : ∀ xs, Legal xs → Feasible xs (run xs)
  committed : ∀ xs ys, Legal (xs ++ ys) → ∃ tail, run (xs ++ ys) = run xs ++ tail

/-- A single additive constant works for every input and every offline schedule. -/
def Competitive (A : Algorithm m) (c : ℝ) : Prop :=
  ∃ B : ℝ, ∀ (xs : List Job) (s : Schedule m), Legal xs → Feasible xs s →
    load s ≤ c * load (A.run xs) + B

/-- The witnesses even have strictly increasing release times. -/
def LowerBound : Prop :=
  ∀ (m : ℕ), 576 ≤ m → ∀ (A : Algorithm m) (c : ℝ),
    0 ≤ c → c < 1151 / 575 → ∀ B : ℝ,
      ∃ (xs : List Job) (s : Schedule m), Legal xs ∧
        xs.Pairwise (fun i j => i.r < j.r) ∧ Feasible xs s ∧
        c * load (A.run xs) + B < load s

/-- No deterministic algorithm attains the conjectured value at unit slack. -/
def UnitSlackRefutation : Prop :=
  ∀ (m : ℕ), 576 ≤ m → ¬ ∃ A : Algorithm m, Competitive A (2 + 1 / (m : ℝ))

end

end AdmissionClaim
