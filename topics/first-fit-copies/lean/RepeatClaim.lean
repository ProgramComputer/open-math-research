import Mathlib.Data.List.Basic

/-! Baghel, Ravsky and Segal-Halevi, SAGT 2024, Section 5.1.
A natural-sized instance suffices to test the universal ratio.
The list position is the item identity, also when several sizes agree. -/
namespace Repeated

abbrev Bins := List (List ℕ)

def size (d : List ℕ) (i : ℕ) : ℕ := d[i]?.getD 0

def used (d b : List ℕ) : ℕ := (b.map (size d)).sum

def valid (cap : ℕ) (d : List ℕ) : Prop :=
  0 < cap ∧ ∀ x ∈ d, 0 < x ∧ x ≤ cap

/-- Each identity must occur k times, in k different bins. -/
def feasible (cap k : ℕ) (d : List ℕ) (bs : Bins) : Prop :=
  (∀ b ∈ bs, b.Nodup ∧ used d b ≤ cap ∧ ∀ i ∈ b, i < d.length) ∧
  ∀ i ∈ List.range d.length, bs.flatten.count i = k

def place (cap : ℕ) (d : List ℕ) (i : ℕ) : Bins → Bins
  | [] => [[i]]
  | b :: rest =>
    if i ∉ b ∧ used d b + size d i ≤ cap then (i :: b) :: rest
    else b :: place cap d i rest

def firstFit (cap k : ℕ) (d : List ℕ) : Bins :=
  (List.replicate k (List.range d.length)).flatten.foldl
    (fun bs i => place cap d i bs) []

/-- The conjectured upper bound must hold against every feasible comparator
because the optimum uses no more bins than any such packing. -/
def Claim : Prop :=
  ¬ ∀ (cap k : ℕ) (d : List ℕ), 1 < k → valid cap d →
    ∀ bs : Bins, feasible cap k d bs →
      8 * (firstFit cap k d).length ≤ 11 * bs.length

end Repeated
