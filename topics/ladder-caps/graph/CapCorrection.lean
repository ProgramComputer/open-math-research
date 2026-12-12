import FreeGraph
import Mathlib.Order.Interval.Finset.Nat

open Polynomial
open scoped Classical

noncomputable section

namespace Six

/-- Connected components of the selected edge set that violate the edge cap. -/
def oversizedBlocks (s : ℕ) (A : Piece) : Packing :=
  (blocks A).filter fun a => s < a.card

/-- Mark a component with exactly `k` edges and weight the other components by `-1`.
The outer sum runs over the original selected edge subsets of the board. -/
def markedAtSize (R : Type*) [Ring R] (B : Piece) (k : ℕ) : R :=
  ∑ A ∈ B.powerset, ∑ a ∈ blocks A,
    if a.card = k then (-1 : R) ^ ((blocks A).erase a).card else 0

theorem markedAtSize_intCast (B : Piece) (k : ℕ) :
    ((markedAtSize ℤ B k : ℤ) : ℝ) = markedAtSize ℝ B k := by
  unfold markedAtSize
  push_cast
  refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun a _ => ?_))
  split <;> norm_cast

theorem markedAtSize_eq_zero_of_gt (R : Type*) [Ring R] {B : Piece} {k : ℕ}
    (h : B.card < k) : markedAtSize R B k = 0 := by
  unfold markedAtSize
  apply Finset.sum_eq_zero
  intro A hA
  apply Finset.sum_eq_zero
  intro a ha
  have hc : a.card ≤ B.card := Finset.card_le_card
    ((block_subset ha).trans (Finset.mem_powerset.mp hA))
  exact if_neg (ne_of_lt (hc.trans_lt h))

theorem oversizedBlocks_eq_empty {s : ℕ} {A : Piece} :
    oversizedBlocks s A = ∅ ↔ Small s (blocks A) := by
  simp [oversizedBlocks, Finset.filter_eq_empty_iff, Small, not_lt]

private theorem disjoint_blocks {A a b : Piece}
    (ha : a ∈ blocks A) (hb : b ∈ blocks A) (hab : a ≠ b) :
    Disjoint a b := by
  apply Finset.disjoint_left.mpr
  intro e hea heb
  apply hab
  exact (blocks_valid A).2 a ha b hb
    ⟨e.1, ⟨e, hea, Or.inl rfl⟩, ⟨e, heb, Or.inl rfl⟩⟩

/-- If the board has fewer than twice the least oversized component size, an
edge subset can have at most one oversized component. -/
theorem oversizedBlocks_card_le_one {s : ℕ} {A B : Piece} (hAB : A ⊆ B)
    (hB : B.card < 2 * (s + 1)) :
    (oversizedBlocks s A).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro a b ha hb
  obtain ⟨ha, hsa⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb, hsb⟩ := Finset.mem_filter.mp hb
  by_contra hne
  have hu := Finset.card_le_card (Finset.union_subset
    ((block_subset ha).trans hAB) ((block_subset hb).trans hAB))
  rw [Finset.card_union_of_disjoint (disjoint_blocks ha hb hne)] at hu
  omega

private theorem correction_for_subset {s : ℕ} {A : Piece}
    (hsmall : (oversizedBlocks s A).card ≤ 1) :
    ((if Small s (blocks A) then (-1 : ℝ) ^ (blocks A).card else 0) -
      (-1 : ℝ) ^ (blocks A).card) =
      ∑ a ∈ oversizedBlocks s A, (-1 : ℝ) ^ ((blocks A).erase a).card := by
  by_cases hgood : Small s (blocks A)
  · simp [hgood, oversizedBlocks_eq_empty.mpr hgood]
  · have hne : oversizedBlocks s A ≠ ∅ :=
      fun h => hgood (oversizedBlocks_eq_empty.mp h)
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hands : oversizedBlocks s A = {a} := by
      ext b
      simp only [Finset.mem_singleton]
      exact ⟨fun hb => Finset.card_le_one_iff.mp hsmall hb ha,
        fun h => h.symm ▸ ha⟩
    have hamem : a ∈ blocks A := (Finset.mem_filter.mp ha).1
    simp only [hgood, if_false, zero_sub, hands, Finset.sum_singleton]
    rw [← Finset.card_erase_add_one hamem, pow_succ]
    ring

/-- Sum the marked enumerator over precisely the component sizes that violate
the cap. The upper cutoff is the number of geometric board edges. -/
theorem sum_markedAtSize (R : Type*) [Ring R] (B : Piece) (s : ℕ) :
    ∑ k ∈ Finset.Ioc s B.card, markedAtSize R B k =
      ∑ A ∈ B.powerset, ∑ a ∈ oversizedBlocks s A,
        (-1 : R) ^ ((blocks A).erase a).card := by
  unfold markedAtSize
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A hA
  rw [Finset.sum_comm, oversizedBlocks, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  have hcard : a.card ≤ B.card := Finset.card_le_card
    ((block_subset ha).trans (Finset.mem_powerset.mp hA))
  simp [Finset.mem_Ioc, hcard]

/-- The capped-minus-uncapped value at `-1` is the signed sum over choices
of an oversized component, when the board cannot contain two of them. -/
theorem eval_neg_one_sub_free_eq_marked_tail (s n : ℕ)
    (h : (grid n).card < 2 * (s + 1)) :
    (poly s n).eval (-1) - (Free.poly n).eval (-1) =
      ∑ k ∈ Finset.Ioc s (grid n).card, markedAtSize ℝ (grid n) k := by
  rw [Free.poly_eq_capped n (grid n).card le_rfl, poly_sum, poly_sum,
    sum_markedAtSize]
  have hEval (A : Piece) (c : ℕ) :
      (if Small c (blocks A) then (X : ℝ[X]) ^ (blocks A).card else 0).eval (-1) =
        if Small c (blocks A) then (-1 : ℝ) ^ (blocks A).card else 0 := by
    split <;> simp_all
  simp only [Polynomial.eval_finsetSum, hEval, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro A hA
  have hsub := Finset.mem_powerset.mp hA
  have hgood : Small (grid n).card (blocks A) := by
    intro a ha
    exact Finset.card_le_card ((block_subset ha).trans hsub)
  rw [if_pos hgood]
  exact correction_for_subset (oversizedBlocks_card_le_one hsub h)

/-- The ladder with `n+1` columns has one initial rung and three edges
per additional column. -/
theorem grid_card_succ (n : ℕ) : (grid (n + 1)).card = 3 * n + 1 := by
  induction n with
  | zero => simp [grid]
  | succ n ih =>
    rw [grid, Finset.card_insert_of_notMem (rung_fresh n),
      Finset.card_insert_of_notMem (bottom_edge_fresh n),
      Finset.card_insert_of_notMem (top_edge_fresh n), ih]
    omega

theorem grid_card_eq (n : ℕ) : (grid n).card = 3 * n - 2 := by
  cases n with
  | zero => simp [grid]
  | succ n =>
    rw [grid_card_succ]
    omega

theorem eval_neg_one_sub_free_eq_marked_tail_of_length (s n : ℕ)
    (h : 3 * n - 2 < 2 * (s + 1)) :
    (poly s n).eval (-1) - (Free.poly n).eval (-1) =
      ∑ k ∈ Finset.Ioc s (3 * n - 2), markedAtSize ℝ (grid n) k := by
  rw [← grid_card_eq n] at h ⊢
  exact eval_neg_one_sub_free_eq_marked_tail s n h

#print axioms eval_neg_one_sub_free_eq_marked_tail
#print axioms eval_neg_one_sub_free_eq_marked_tail_of_length
#print axioms markedAtSize_intCast
#print axioms grid_card_eq

end Six
