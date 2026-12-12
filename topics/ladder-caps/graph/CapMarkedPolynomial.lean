import CapCorrection

namespace Six

open Polynomial
open scoped Classical

noncomputable section

/-- The coefficient of `X^k` is the signed original-graph enumerator
for a distinguished connected component of `k` edges. -/
def markedPolynomial (R : Type*) [CommRing R] (B : Piece) : R[X] :=
  ∑ A ∈ B.powerset, ∑ a ∈ blocks A,
    C ((-1 : R) ^ ((blocks A).erase a).card) * X ^ a.card

theorem coeff_markedPolynomial (R : Type*) [CommRing R] (B : Piece) (k : ℕ) :
    (markedPolynomial R B).coeff k = markedAtSize R B k := by
  simp only [markedPolynomial, markedAtSize, finsetSum_coeff, coeff_C_mul_X_pow, eq_comm]

theorem markedAtSize_zero_size (R : Type*) [Ring R] (B : Piece) :
    markedAtSize R B 0 = 0 := by
  unfold markedAtSize
  apply Finset.sum_eq_zero
  intro A _
  apply Finset.sum_eq_zero
  intro a ha
  have hp := Finset.card_pos.mpr ((blocks_valid A).1 a ha).nonempty
  exact if_neg (Nat.ne_of_gt hp)

theorem eval_neg_one_sub_free_eq_marked_coeff_tail (s n : ℕ)
    (h : 3 * n - 2 < 2 * (s + 1)) :
    (poly s n).eval (-1) - (Free.poly n).eval (-1) =
      ∑ k ∈ Finset.Ioc s (3 * n - 2), (markedPolynomial ℝ (grid n)).coeff k := by
  simpa only [coeff_markedPolynomial] using
    eval_neg_one_sub_free_eq_marked_tail_of_length s n h

#print axioms coeff_markedPolynomial
#print axioms markedAtSize_zero_size
#print axioms eval_neg_one_sub_free_eq_marked_coeff_tail

end
end Six
