import BlockClaim
import BlockGrowth
import BlockNegative
import BlockPositive

namespace Blocks
open Polynomial

private theorem counts_pos (n d r L : ℕ) (hr : 0 < r) (hd : r ≤ d) (hL : 0 < L)
    (k : ℕ) (hk : k ≤ top n d r) : 0 < count n d r L k :=
  (Nat.pow_pos (base_pos hr hk)).trans_le (bounds n d r L k hr hd hL).1

private theorem support (n d r L : ℕ) (hr : 0 < r) (hd : r ≤ d) (hL : 0 < L) :
    (poly n d r L).natDegree = top n d r ∧
    (∀ k, (poly n d r L).coeff k = (count n d r L k : ℝ)) ∧
    (∀ k, 0 < count n d r L k ↔ k ≤ top n d r) := by
  have hz (k) (hk : top n d r < k) : count n d r L k = 0 := by
    have h := (bounds n d r L k hr hd hL).2
    rw [base_zero hr hk, zero_pow hL.ne', mul_zero] at h
    exact Nat.eq_zero_of_le_zero h
  have hc (k) : (poly n d r L).coeff k = (count n d r L k : ℝ) := by
    rw [poly, finsetSum_coeff]
    by_cases hk : k ≤ top n d r
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
      · simp
      · intro i _ hi
        rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hi)]
    · rw [hz k (by omega), Nat.cast_zero]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  refine ⟨?_, hc, fun k => ⟨fun hp => le_of_not_gt (fun h => hp.ne' (hz k h)),
    counts_pos n d r L hr hd hL k⟩⟩
  apply le_antisymm
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [hc,hz i hi, Nat.cast_zero]
  · apply le_natDegree_of_ne_zero
    rw [hc]
    exact (Nat.cast_pos.mpr (counts_pos n d r L hr hd hL _ le_rfl)).ne'

private theorem good (n d r B : ℕ) (hr : 0 < r) (hd : r ≤ d) (h : r ∣ d) :
    ∃ W : ℕ, ∀ L ≥ W, (poly n d r L).Splits ∧
    (∀ i : ℕ, i+2 ≤ top n d r →
      B * count n d r L i * count n d r L (i+2) < count n d r L (i+1)^2) ∧
    (∃ x : Fin (top n d r) → ℝ, StrictMono x ∧
      ∀ j, 0 < x j ∧ (poly n d r L).eval (-x j) = 0) := by
  refine ⟨width n d r (B+16), ?_⟩
  intro L hw
  have hL := wide _ _ _ _ _ hw
  have hgap (b : ℕ) (hb : b ≤ B+16) (i : ℕ) (hi : i+2 ≤ top n d r) :
      b * count n d r L i * count n d r L (i+2) < count n d r L (i+1)^2 := by
    have h' := base_strict n d r i hr h hi
    rw [sq] at h' ⊢
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb))
      (compare_pairs n d r _ L i (i+2) (i+1) (i+1) hr hd hw (by omega) hi h')
  obtain ⟨x,hx,ht⟩ := many_roots (count n d r L) (top n d r)
    (counts_pos n d r L hr hd hL) (hgap 16 (by omega))
  have he (j) : (poly n d r L).eval (-x j) = 0 := by
    simpa only [poly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using (ht j).2
  refine ⟨?_, hgap B (by omega), x, hx, fun j => ⟨(ht j).1, he j⟩⟩
  classical
  let p := poly n d r L
  have hdeg := (support n d r L hr hd hL).1
  have hn : p ≠ 0 := by
    have h0 : 0 < p.coeff 0 := by
      unfold p
      rw [(support n d r L hr hd hL).2.1]
      exact Nat.cast_pos.mpr (counts_pos n d r L hr hd hL 0 (Nat.zero_le _))
    exact fun e => by simp [e] at h0
  have hsub : (Finset.univ.image (fun j => -x j)) ⊆ p.roots.toFinset := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (he j))
  have hc := (Finset.card_le_card hsub).trans p.roots.toFinset_card_le
  have inj : Function.Injective (fun j => -x j) := neg_injective.comp hx.injective
  rw [Finset.card_image_of_injective _ inj,
      Finset.card_univ, Fintype.card_fin] at hc
  exact splits_iff_card_roots.mpr (le_antisymm (card_roots' p) (hdeg.le.trans hc))

private theorem bad (d r M : ℕ) (hr : 0 < r) (hd : r ≤ d) (h : ¬ r ∣ d) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ i : ℕ, ∀ B : ℕ, ∃ W : ℕ, ∀ L ≥ W,
      ¬ (poly n d r L).Splits ∧
      ∀ j ≤ M, i+r*j+2 ≤ top n d r ∧
        B * count n d r L (i+r*j+1)^2 <
          count n d r L (i+r*j) * count n d r L (i+r*j+2) := by
  obtain ⟨N,hN⟩ := progression d r M hr h
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨i,hi⟩ := hN n hn
  refine ⟨i, fun B => ⟨width n d r (B+1), ?_⟩⟩
  intro L hw
  have hgap (j : ℕ) (hj : j ≤ M) :
      (B+1) * count n d r L (i+r*j+1)^2 <
        count n d r L (i+r*j) * count n d r L (i+r*j+2) := by
    obtain ⟨he,hb⟩ := hi j hj
    rw [sq] at hb ⊢
    rw [← mul_assoc]
    exact compare_pairs n d r _ L _ _ _ _ hr hd hw (by omega) (by omega) hb
  refine ⟨?_, fun j hj => ⟨(hi j hj).1, lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.le_succ B)) (hgap j hj)⟩⟩
  apply not_split (count n d r L) _ (i+r*0) (counts_pos n d r L hr hd (wide _ _ _ _ _ hw))
    (hi 0 (Nat.zero_le M)).1
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.succ_pos B)) (hgap 0 (Nat.zero_le M))

theorem dichotomy : FullStatement := by
  intro d r hr hd
  refine ⟨fun n L => support n d r L hr hd, ⟨?_, ?_⟩, ?_, fun h M => bad d r M hr hd h⟩
  · intro h n
    obtain ⟨W,hw⟩ := good n d r 1 hr hd h
    exact ⟨W, fun L hl => (hw L hl).1⟩
  · intro hs
    by_contra hn
    obtain ⟨N,hN⟩ := bad d r 0 hr hd hn
    obtain ⟨_,hi⟩ := hN N le_rfl
    obtain ⟨W,hW⟩ := hi 1
    obtain ⟨V,hV⟩ := hs N
    exact (hW (max W V) (le_max_left _ _)).1 (hV _ (le_max_right _ _))
  · intro h n B
    obtain ⟨W,hw⟩ := good n d r B hr hd h
    exact ⟨W, fun L hl => (hw L hl).2⟩

#print axioms dichotomy
end Blocks
