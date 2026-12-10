import BoxSpec
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace BoxShift
open Finset
namespace Charge
variable {m D : ℕ}

def before (x : Exp m) (i j : Fin m) : Prop := x i < x j ∨ x i = x j ∧ i ≤ j
instance (x : Exp m) (i j : Fin m) : Decidable (before x i j) := by unfold before; infer_instance

theorem first {x : Exp m} {i j : Fin m} (h : before x i j) : x i ≤ x j := by
  unfold before at h; omega

theorem not_back {x : Exp m} {i j : Fin m} (h : before x i j) (ne : i ≠ j) :
    ¬ before x j i := by unfold before at *; omega

def pairs (x : Exp m) : Finset (Fin m × Fin m) :=
  (univ ×ˢ univ).filter fun p => before x p.1 p.2

theorem pair_count (x : Exp m) : 2 * (pairs x).card = m * (m+1) := by
  let f (i j : Fin m) : ℕ := if before x i j then 1 else 0
  have aux (i j : Fin m) : f i j + f j i = 1 + (if i = j then 1 else 0) := by
    unfold f before
    by_cases h : i = j
    · subst j; simp
    · have q : (x j < x i ∨ x j = x i ∧ j ≤ i) ↔ ¬ (x i < x j ∨ x i = x j ∧ i ≤ j) := by omega
      simp only [q, h, if_false]
      by_cases e : (x i < x j ∨ x i = x j ∧ i ≤ j) <;> simp [e]
  have e : (pairs x).card = ∑ i, ∑ j, f i j := by
    rw [pairs, card_filter, sum_product]
  rw [e, two_mul, sum_comm (f := fun i j => f i j) (s := univ) (t := univ)]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  have ee : ∀ i, (∑ j, f j i) + (∑ j, f i j) = m+1 := by
    intro i
    rw [← sum_add_distrib]
    simp only [aux, sum_add_distrib]
    simp
  simp [ee]

abbrev Token (m : ℕ) := Σ _ : Exp m, ℕ × (Fin m × Fin m)
abbrev Slot (m : ℕ) := Σ _ : Exp m, Σ _ : Fin m, ℕ

def tokens (D : ℕ) (M : Finset (Exp m)) (h : Exp m → ℕ) : Finset (Token m) :=
  M.sigma fun x => range (D*h x) ×ˢ pairs x

def slots (M : Finset (Exp m)) : Finset (Slot m) :=
  M.sigma fun y => univ.sigma fun i => range (y i)

theorem token_count (D : ℕ) (M : Finset (Exp m)) (h : Exp m → ℕ) :
    2 * (tokens D M h).card = capacity m D * budget M h := by
  simp only [tokens, card_sigma, card_product, card_range, budget, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [show 2*(D*h x*(pairs x).card) = D*h x*(2*(pairs x).card) by ring, pair_count]
  unfold capacity
  ring

theorem slot_count (M : Finset (Exp m)) : (slots M).card = weight M := by
  simp only [slots, card_sigma, card_range, weight]

/-- Off the diagonal, lower the entire prefix through j by b+1. -/
def down (x : Exp m) (b : ℕ) (j k : Fin m) : Exp m :=
  fun i => if j ≠ k ∧ before x i j then x i - (b+1) else x i

def mark (x : Exp m) (b : ℕ) (j k : Fin m) : ℕ :=
  if j = k then b else x j - 1

def charge : Token m → Slot m
  | ⟨x,b,j,k⟩ => ⟨down x b j k,k,mark x b j k⟩

theorem valid {M : Finset (Exp m)} {h : Exp m → ℕ} (hf : Fits D M h) :
    Set.MapsTo charge (tokens D M h : Set (Token m)) (slots M : Set (Slot m)) := by
  rintro ⟨x,b,j,k⟩ ht
  simp only [mem_coe, tokens, mem_sigma, mem_product, mem_range, pairs, mem_filter,
    mem_univ, and_self, true_and] at ht
  obtain ⟨hx,hb,hjk⟩ := ht
  obtain ⟨lo,closed⟩ := hf x hx
  simp only [charge, mem_coe, slots, mem_sigma, mem_univ, true_and, mem_range]
  constructor
  · apply closed
    intro i
    unfold down; split <;> omega
  · have := lo k
    have := first hjk
    have no : ¬ (j ≠ k ∧ before x k j) := fun h => not_back hjk h.1 h.2
    rw [down, if_neg no, mark]
    split <;> omega

theorem cut {x : Exp m} {b : ℕ} (hb : ∀ i, b < x i) (i j k : Fin m) :
    down x b j k i ≤ mark x b j k ↔ j ≠ k ∧ before x i j := by
  have hi := hb i
  have hj := hb j
  by_cases e : j = k
  · simp [down,mark,e,hi.not_ge]
  · by_cases a : before x i j
    · rw [down,if_pos ⟨e,a⟩,mark,if_neg e]
      exact iff_of_true (by have := first a; omega) ⟨e,a⟩
    · have h : x j ≤ x i := by unfold before at a; omega
      have n : ¬ (j ≠ k ∧ before x i j) := fun w => a w.2
      rw [down,if_neg n,mark,if_neg e]
      exact iff_of_false (not_le_of_gt (lt_of_lt_of_le (Nat.sub_lt (by omega) (by decide)) h)) n

theorem restore {x : Exp m} {b : ℕ} (hb : ∀ i, b < x i) (i j k : Fin m) :
    x i = if down x b j k i ≤ mark x b j k then down x b j k i + (b+1)
          else down x b j k i := by
  rw [if_congr (cut hb i j k) rfl rfl,down]
  have := hb i
  split <;> omega

theorem peak {x : Exp m} {b : ℕ} {j k : Fin m} (hb : ∀ i, b < x i) (ne : j ≠ k) :
    down x b j k j ≤ mark x b j k ∧
    down x b j k j + b = mark x b j k ∧
    ∀ i, down x b j k i ≤ mark x b j k → before (down x b j k) i j := by
  have h := hb j
  have e : before x j j := Or.inr ⟨rfl, le_rfl⟩
  refine ⟨(cut hb j j k).mpr ⟨ne,e⟩, ?_, ?_⟩
  · rw [down,if_pos ⟨ne,e⟩,mark,if_neg ne]; omega
  intro i hi
  have hi' := (cut hb i j k).mp hi
  have := hb i
  unfold before
  rw [down, if_pos hi', down, if_pos ⟨ne,e⟩]
  unfold before at hi'
  omega

theorem recover {x x' : Exp m} {b b' : ℕ} {j j' k : Fin m}
    (hb : ∀ i, b < x i) (hb' : ∀ i, b' < x' i)
    (hy : down x b j k = down x' b' j' k)
    (ha : mark x b j k = mark x' b' j' k) :
    x = x' ∧ b = b' ∧ j = j' := by
  have eq : b = b' ∧ j = j' := by
    by_cases e : j = k
    · by_cases e' : j' = k
      · exact ⟨by simpa [mark,e,e'] using ha, e.trans e'.symm⟩
      · have h := (peak hb' e').1
        rw [← hy, ← ha] at h
        exact ((cut hb j' j k).mp h).1 e |>.elim
    · obtain ⟨h,eq,high⟩ := peak hb e
      rw [hy, ha] at h eq high
      have e' := ((cut hb' j j' k).mp h).1
      obtain ⟨h',eq',high'⟩ := peak hb' e'
      have same : j = j' := by
        by_contra ne
        exact not_back (high' j h) ne (high j' h')
      subst j'
      exact ⟨Nat.add_left_cancel (eq.trans eq'.symm),rfl⟩
  refine ⟨?_,eq⟩
  funext i
  exact (restore hb i j k).trans (by rw [hy,ha,eq.1]; exact (restore hb' i j' k).symm)

theorem injective {M : Finset (Exp m)} {h : Exp m → ℕ} (hf : Fits D M h) :
    Set.InjOn charge (tokens D M h : Set (Token m)) := by
  rintro ⟨x,b,j,k⟩ hx ⟨x',b',j',k'⟩ hx' he
  simp only [mem_coe, tokens, mem_sigma, mem_product, mem_range] at hx hx'
  have hy := congrArg Sigma.fst he
  have hk : k = k' := congrArg (fun s : Slot m => s.2.1) he
  have ha := congrArg (fun s : Slot m => s.2.2) he
  subst k'
  obtain ⟨rfl,rfl,rfl⟩ := recover (x:=x) (x':=x') (b:=b) (b':=b') (j:=j) (j':=j') (k:=k)
    (fun i => hx.2.1.trans_le ((hf x hx.1).1 i))
    (fun i => hx'.2.1.trans_le ((hf x' hx'.1).1 i)) hy ha
  rfl
end Charge

open Charge in
theorem upper (m D : ℕ) : Upper m D := by
  intro M h hf
  rw [← token_count, ← slot_count]
  exact Nat.mul_le_mul_left _ (Finset.card_le_card_of_injOn charge (valid hf) (injective hf))

#print axioms upper
end BoxShift
