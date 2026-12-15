import VerticalCore
import VerticalMoment
import PrimeCorrelation

open Finset
namespace Vertical

variable {p : ℕ} [Fact p.Prime]

open Polynomial in
private theorem cubic_fiber (A u : ZMod p) (S : Finset (ZMod p)) :
    (S.filter fun x => u = cubic A x).card ≤ 3 := by
  let f : Polynomial (ZMod p) := X^3 + C A * X - C u
  have lin : (C A * X).natDegree < 3 :=
    lt_of_le_of_lt (natDegree_C_mul_le A X) (by simp)
  have lead : (X^3 + C A * X).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rwa [natDegree_X_pow]
  have deg : f.natDegree = 3 := by
    unfold f
    rw [natDegree_sub_eq_left_of_natDegree_lt, lead]
    simp [lead]
  have hne : f ≠ 0 := by
    intro hz
    simp [hz] at deg
  refine (Polynomial.card_le_degree_of_subset_roots (p := f) ?_).trans deg.le
  intro x hx
  have he := (mem_filter.mp (show x ∈ S.filter (fun v => u = cubic A v) from hx)).2
  rw [mem_roots hne]
  simp [IsRoot, f, he, cubic]

private theorem collision_bound (A : ZMod p) (S : Finset (ZMod p)) :
    VerticalMoment.collisionCount S (cubic A) ≤ 3 * S.card := by
  unfold VerticalMoment.collisionCount
  rw [card_filter, sum_product, mul_comm]
  calc
    _ ≤ ∑ _x ∈ S, 3 := by
      apply sum_le_sum
      intro x _
      simpa only [card_filter] using cubic_fiber A (cubic A x) S
    _ = _ := by simp

/-- Discarding pairs with equal cubic values loses at most three partners per input. -/
theorem pair_bound (A : ZMod p) (S : Finset (ZMod p)) :
    S.card^2 ≤ (pairs A S).card + 3*S.card := by
  have h := collision_bound A S
  unfold VerticalMoment.collisionCount at h
  have he := card_filter_add_card_filter_not (s := S ×ˢ S)
    (fun t => cubic A t.1 = cubic A t.2)
  rw [card_product] at he
  unfold pairs
  rw [pow_two]
  exact he.symm.le.trans ((Nat.add_le_add_right h _).trans_eq (add_comm _ _))

private theorem square_fiber (v : ZMod p) :
    (univ.filter fun y : ZMod p => y^2 = v).card ≤
      2 * (if ∃ y : ZMod p, y^2 = v then 1 else 0) := by
  split
  · rename_i h
    obtain ⟨y,hy⟩ := h
    rw [mul_one]
    refine (card_le_card (t := {y,-y}) ?_).trans card_le_two
    intro z hz
    have hz' := (mem_filter.mp hz).2.trans hy.symm
    simpa only [mem_insert, mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp hz'
  · rename_i h
    have he : (univ.filter fun y : ZMod p => y^2 = v) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      exact h ⟨y,(mem_filter.mp hy).2⟩
    simp [he]

private theorem point_bound (A : ZMod p) (S : Finset (ZMod p)) (b : ZMod p) :
    VerticalMoment.pointCount S (cubic A) b ≤ 2 * (live A S b).card := by
  unfold VerticalMoment.pointCount live
  rw [card_filter, sum_product, card_filter, mul_sum]
  apply sum_le_sum
  intro x _
  simpa only [card_filter] using square_fiber (cubic A x + b)

/-- The number of shifts supporting fewer than a quarter of the prescribed abscissas. -/
theorem sparse_bound (hp : 3 < p) (A : ZMod p) (S : Finset (ZMod p)) :
    S.card * (univ.filter fun b : ZMod p => 4 * (live A S b).card < S.card).card ≤ 12 * p := by
  let bad := univ.filter fun b : ZMod p => 4 * (live A S b).card < S.card
  let err := fun b => (VerticalMoment.pointCount S (cubic A) b : ℤ) - (S.card : ℤ)
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hmoment := VerticalMoment.second_moment hchar
    (PrimeCorrelation.zmod_autocorrelation (show 2 < p by omega)) S (cubic A)
  have total : (∑ b : ZMod p, err b ^ 2) ≤ (p : ℤ) * (3 * (S.card : ℤ)) := by
    unfold err
    rw [hmoment]
    refine (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact_mod_cast collision_bound A S
  have lower : (bad.card : ℤ) * (S.card : ℤ)^2 ≤ 4 * (∑ b : ZMod p, err b ^ 2) := by
    calc
      _ = ∑ _b ∈ bad, (S.card : ℤ)^2 := by simp
      _ ≤ ∑ b ∈ bad, 4 * err b ^ 2 := by
        apply sum_le_sum
        intro b hb
        have he : 4 * (live A S b).card < S.card := (mem_filter.mp hb).2
        have hq := point_bound A S b
        have hb' : (S.card : ℤ) ≤ -2 * err b := by unfold err; omega
        have hh := pow_le_pow_left₀ (show (0 : ℤ) ≤ S.card by positivity) hb' 2
        nlinarith
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg fun b => sq_nonneg (err b))
          (by norm_num)
  by_cases hs : S.card = 0
  · simp [hs]
  have h : (S.card : ℤ) * bad.card ≤ 12 * (p : ℤ) := by
    apply Int.le_of_mul_le_mul_right (a := S.card) _ (by positivity)
    nlinarith
  exact_mod_cast h

end Vertical

#print axioms Vertical.pair_bound
#print axioms Vertical.sparse_bound
