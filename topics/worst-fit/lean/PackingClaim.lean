import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Online maximum resource bin packing.
Boyar et al., 2004, §4, Conjecture 9, and 2006, §4, Conjecture 12. -/
namespace WorstFit

abbrev Bins := Multiset ℝ

/-- Opening requires strict overflow in every old bin. Otherwise add to a
single bin, choosing a minimum load when the Worst Fit flag is set. -/
inductive Step (wf : Bool) (x : ℝ) : Bins → Bins → Prop
  | start (B : Bins) (forced : ∀ u ∈ B, 1 < u + x) :
      Step wf x B (x ::ₘ B)
  | add (u : ℝ) (B : Bins) (fits : u + x ≤ 1)
      (pick : wf = true → ∀ v ∈ B, u ≤ v) :
      Step wf x (u ::ₘ B) ((u + x) ::ₘ B)

/-- Both packings read the same list in its given order. -/
inductive Packs (wf : Bool) : List ℝ → Bins → Bins → Prop
  | nil (A : Bins) : Packs wf [] A A
  | cons {x : ℝ} {xs : List ℝ} {A B C : Bins}
      (move : Step wf x A B) (rest : Packs wf xs B C) :
      Packs wf (x :: xs) A C

def Claim : Prop :=
  (∀ (xs : List ℝ) (W C : Bins), (∀ x ∈ xs, 0 < x ∧ x ≤ 1) →
    Packs true xs 0 W → Packs false xs 0 C → 2 * C.card ≤ 3 * W.card) ∧
  (∀ c b : ℝ, c < 3 / 2 →
    ∃ (xs : List ℝ) (W C : Bins), (∀ x ∈ xs, 0 < x ∧ x ≤ 1 / 2) ∧
      Packs true xs 0 W ∧ Packs false xs 0 C ∧
      c * (W.card : ℝ) + b < (C.card : ℝ))

end WorstFit
