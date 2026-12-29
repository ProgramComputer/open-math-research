import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential

/-! Soto and Valdevenito, arXiv:2609.19016v1, §§2–2.2, 2.5.2.
A sufficient subclass of one-query ordinal rules. Ranks and arrival
slots start at zero. The ordering key t is fixed before all draws. -/

noncomputable section
open Finset
open scoped Classical
namespace Query

abbrev OrderKey := ℕ → ℕ
abbrev Mask := ℕ → Bool

def push (v : Bool) (b : Mask) : Mask
  | 0 => v
  | k+1 => b k

/-- Independent sample indicators. Equivalently, a binomial size
and a uniform subset of the chosen size. -/
def draw (p : ℝ) : ℕ → (Mask → ℝ) → ℝ
  | 0, f => f (fun _ => false)
  | m+1, f => p * draw p m (fun b => f (push true b)) +
    (1-p) * draw p m (fun b => f (push false b))

/-- Number of unseen ranks better than every sample, and the remaining
sample indicators strictly below the best sample. Only the first number
is returned by the count oracle. -/
def scan : ℕ → Mask → ℕ × Mask
  | 0, _ => (0, fun _ => false)
  | m+1, b =>
    let tail := fun i => b (i+1)
    if b 0 then (0, tail) else
      let a := scan m tail
      (a.1+1, a.2)

/-- Before the first high arrival, was there a candidate between the
best and second best samples? If there is only one sample, the lower
threshold is zero. Index i is relative to the suffix after the best
sample. All bits up to and including i must be false. -/
def signal (n : ℕ) (t : OrderKey) (r : ℕ) (suffix : Mask) : Bool :=
  decide (∃ i, r+1+i < n ∧ (∀ j ≤ i, suffix j = false) ∧
    ∀ k < r, t (r+1+i) < t k)

/-- Zero-based slot among the r arrivals above the sample maximum. -/
def slot (t : OrderKey) (r i : ℕ) : ℕ :=
  ((range r).filter (fun j => t j < t i)).card

def beaten (t : OrderKey) (r j : ℕ) : Prop :=
  ∃ i < r, slot t r i = j ∧ ∃ k < i, t k < t i

/-- At the first high arrival, draw a slot using only n, the count
reply and the observed bit. An optional retry applies if this slot
is a nonrecord. It selects the last high slot if still ahead. -/
structure Rule where
  weight : ℕ → ℕ → Bool → ℕ → ℝ
  retry : ℕ → ℕ → Bool
  pos : ∀ n r y j, j < r → 0 ≤ weight n r y j
  total : ∀ n r y, 0 < r → ∑ j ∈ range r, weight n r y j = 1

def wins (a : Rule) (n : ℕ) (t : OrderKey) (r j : ℕ) : Prop :=
  j = slot t r 0 ∨
  (a.retry n r = true ∧ beaten t r j ∧ j+1 < r ∧ slot t r 0 + 1 = r)

def score (a : Rule) (n : ℕ) (t : OrderKey) (r : ℕ) (b : Mask) : ℝ :=
  ∑ j ∈ range r, if wins a n t r j then a.weight n r (signal n t r b) j else 0

def chance (a : Rule) (p : ℝ) (n : ℕ) (t : OrderKey) : ℝ :=
  draw p n fun b => score a n t (scan n b).1 (scan n b).2

def size : ℕ → Mask → ℕ
  | 0, _ => 0
  | m+1, b => size m (fun i => b (i+1)) + (if b 0 then 1 else 0)

def point (n : ℕ) (u b : Mask) : ℝ :=
  if ∀ i < n, b i = u i then 1 else 0

/-- The mask law is normalized and gives every specific subset of
size s exactly the same probability, including the empty and full ones. -/
def sampleLaw (p : ℝ) : Prop :=
  ∀ n, draw p n (fun _ => 1) = 1 ∧
    ∀ u, draw p n (point n u) = p ^ size n u * (1-p) ^ (n - size n u)

def guarantee (c : ℝ) : Prop :=
  ∃ (p : ℝ) (a : Rule), 0 < p ∧ p < 1 ∧ sampleLaw p ∧
    ∀ n, 0 < n → ∀ t : OrderKey, Function.Injective t → c ≤ chance a p n t

def Claim : Prop :=
  1 / Real.exp 1 < 9197/25000 ∧ guarantee (9197/25000)

end Query
end
