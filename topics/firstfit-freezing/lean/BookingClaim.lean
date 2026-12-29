import Mathlib.Data.Finset.Card

/-! Abels, Anapolska and Büsing, Acta Informatica 63, article 27,
§5 after Corollary 17. Slots at and before the arrival time are immutable.
Job labels are fresh natural numbers. Slots are natural numbers. -/
namespace Booking

abbrev Offers := ℕ → Finset ℕ
abbrev Placement := ℕ → ℕ

structure State where
  jobs : Finset ℕ
  loc : Placement
  now : ℕ

def Feasible (F : Offers) (a : State) : Prop :=
  Set.InjOn a.loc a.jobs ∧ ∀ j ∈ a.jobs, a.loc j ∈ F j

def put (f : Placement) (j s : ℕ) : Placement :=
  fun i => if i = j then s else f i

/-- An alternating path from a new job to a future slot. Its indices are
the number of old jobs displaced, the last slot, all visited slots and
the assignment after flipping the path. The last slot may still be full. -/
inductive Path (F : Offers) (a : State) (i : ℕ) :
    ℕ → ℕ → Finset ℕ → Placement → Prop where
  | start {s} (edge : s ∈ F i) (future : a.now < s) :
      Path F a i 0 s {s} (put a.loc i s)
  | push {r s S f j t} (pref : Path F a i r s S f)
      (old : j ∈ a.jobs) (matched : a.loc j = s)
      (edge : t ∈ F j) (future : a.now < t) (fresh : t ∉ S) :
      Path F a i (r+1) t (insert t S) (put f j t)

def Augment (F : Offers) (a : State) (i r : ℕ) (f : Placement) : Prop :=
  ∃ s S, Path F a i r s S f ∧ s ∉ a.jobs.image a.loc

/-- The bound allows every shortest path, including the earliest-terminal
tie rule. Values of a placement outside the accepted set are immaterial. -/
def Step (F : Offers) (a b : State) : Prop :=
  a.now ≤ b.now ∧ ∃ i, i ∉ a.jobs ∧ (∀ s ∈ F i, a.now < s) ∧
  ((b.jobs = a.jobs ∧ (∀ j ∈ a.jobs, b.loc j = a.loc j) ∧
    ¬ ∃ r f, Augment F a i r f) ∨
   (b.jobs = insert i a.jobs ∧ ∃ r f, Augment F a i r f ∧
    (∀ j ∈ b.jobs, b.loc j = f j) ∧ ∀ l g, Augment F a i l g → r ≤ l))

def moves (a b : State) : ℕ := (a.jobs.filter fun j => b.loc j ≠ a.loc j).card

/-- Count every old job that changes slots, once per reassignment.
The final clock can equal the last arrival time. -/
inductive Run (F : Offers) : State → ℕ → Prop where
  | empty {a : State} (h : a.jobs = ∅) : Run F a 0
  | next {a b r} (before : Run F a r) (step : Step F a b) (ok : Feasible F b) :
      Run F b (r + moves a b)

/-- A finite explicit bound for every accepted population m and
every integer L at least ceil(log₂ m). It also covers m = 0. -/
def Claim : Prop :=
  ∀ F a r, Run F a r → ∀ L : ℕ, a.jobs.card ≤ 2^L → r ≤ a.jobs.card * L * (L+1)

end Booking
