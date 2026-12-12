import CapCorrection

namespace Six

open Polynomial
open scoped Classical

noncomputable section

/-- The marked count with an arbitrary weight for each unmarked component. -/
def markedAtSizeValue {R : Type*} [CommSemiring R] (t : R) (B : Piece) (k : ℕ) : R :=
  ∑ A ∈ B.powerset, ∑ a ∈ blocks A,
    if a.card = k then t ^ ((blocks A).erase a).card else 0

theorem markedAtSizeValue_neg_one (R : Type*) [CommRing R] (B : Piece) (k : ℕ) :
    markedAtSizeValue (-1 : R) B k = markedAtSize R B k := rfl

theorem sum_markedAtSizeValue {R : Type*} [CommSemiring R]
    (t : R) (B : Piece) (s : ℕ) :
    ∑ k ∈ Finset.Ioc s B.card, markedAtSizeValue t B k =
      ∑ A ∈ B.powerset, ∑ a ∈ oversizedBlocks s A, t ^ ((blocks A).erase a).card := by
  unfold markedAtSizeValue
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A hA
  rw [Finset.sum_comm, oversizedBlocks, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  have hcard : a.card ≤ B.card := Finset.card_le_card
    ((block_subset ha).trans (Finset.mem_powerset.mp hA))
  simp [Finset.mem_Ioc, hcard]

private theorem correctionTerm {s : ℕ} {A : Piece}
    (hsmall : (oversizedBlocks s A).card ≤ 1) :
    (if Small s (blocks A) then (X : ℝ[X]) ^ (blocks A).card else 0) +
      X * ∑ a ∈ oversizedBlocks s A, X ^ ((blocks A).erase a).card =
    X ^ (blocks A).card := by
  by_cases hgood : Small s (blocks A)
  · simp [hgood, oversizedBlocks_eq_empty.mpr hgood]
  · have hne : oversizedBlocks s A ≠ ∅ :=
      fun h => hgood (oversizedBlocks_eq_empty.mp h)
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hs : oversizedBlocks s A = {a} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨ha, fun _ hb => Finset.card_le_one_iff.mp hsmall hb ha⟩
    have hamem : a ∈ blocks A := (Finset.mem_filter.mp ha).1
    simp only [hgood, if_false, zero_add, hs, Finset.sum_singleton]
    rw [← Finset.card_erase_add_one hamem, pow_succ, mul_comm]

/-- The cap subtracts precisely those configurations with one oversized
component. Its extra factor restores the weight of the marked component. -/
theorem poly_eq_free_sub_marked_tail (s n : ℕ)
    (h : (grid n).card < 2 * (s + 1)) :
    poly s n = Free.poly n - X *
      ∑ k ∈ Finset.Ioc s (grid n).card, markedAtSizeValue (X : ℝ[X]) (grid n) k := by
  apply eq_sub_iff_add_eq.mpr
  rw [Free.poly_eq_capped n (grid n).card le_rfl, poly_sum, poly_sum,
    sum_markedAtSizeValue, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A hA
  have hsub := Finset.mem_powerset.mp hA
  have hgood : Small (grid n).card (blocks A) := by
    intro a ha
    exact Finset.card_le_card ((block_subset ha).trans hsub)
  rw [if_pos hgood]
  exact correctionTerm (oversizedBlocks_card_le_one hsub h)

#print axioms poly_eq_free_sub_marked_tail

end
end Six
