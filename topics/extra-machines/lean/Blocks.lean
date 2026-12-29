import Scale

noncomputable section
namespace Extra
open Finset

def block (i a : ℕ) : Finset Idx := ({i} : Finset ℕ) ×ˢ range a

@[simp] lemma mem_block {j : Idx} {i a : ℕ} :
    j ∈ block i a ↔ j.1 = i ∧ j.2 < a := by
  simp only [block, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]

@[simp] lemma card_block (i a : ℕ) : (block i a).card = a := by simp [block]

def add (x : Input) (i a : ℕ) (r p : ℝ) : Input where
  jobs := x.jobs ∪ block i a
  rel j := if j.1 = i then r else x.rel j
  len j := if j.1 = i then p else x.len j

def stage (x : Input) (i : ℕ) (t : ℝ) :=
  add x (i+1) (size (i+1)) t (dur (size (i+1)))

def pad (y : Input) (n : ℕ) := add y 0 (n - y.jobs.card) 2 (dur n)
def stop (x : Input) (i n : ℕ) (t : ℝ) := pad (stage x i t) n
def base (x : Input) := ∑ j ∈ x.jobs, x.rel j

/-- Earlier jobs admit a serial order, ignoring releases, with a reserved
amount of space at the end of the unit interval. -/
structure Fits (i : ℕ) (x : Input) (u : Start) : Prop where
  bound : ∀ j ∈ x.jobs, 0 ≤ u j ∧ u j + x.len j ≤ 1 - 1 / (size i : ℝ)
  sep : ∀ j ∈ x.jobs, ∀ k ∈ x.jobs, j ≠ k →
    u j + x.len j ≤ u k ∨ u k + x.len k ≤ u j

structure Past (i : ℕ) (t : ℝ) (x : Input) : Prop where
  time : 0 ≤ t
  slack : t + dur (size i) / 2 ≤ 1
  card : x.jobs.card < 2 * size i
  names : ∀ j ∈ x.jobs, 0 < j.1 ∧ j.1 ≤ i
  data : ∀ j ∈ x.jobs, 0 ≤ x.rel j ∧ x.rel j ≤ t ∧
    dur (size i) ≤ x.len j ∧ x.len j ≤ dur 256
  longest : i ≠ 0 → ∃ j ∈ x.jobs, x.len j = dur 256
  room : ∃ u, Fits i x u

end Extra
end
