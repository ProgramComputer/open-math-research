import MarkedCompression

noncomputable section

namespace CapRationalEndpoint

open Polynomial LadderMark

/-- The tail of the finite marked row, where the row index is one less than
the number of original ladder columns. -/
def rowTail (s i : ℕ) : ℝ :=
  (markedU (-1 : ℝ) i).eval 1 -
    ∑ k ∈ Finset.range (s+1), (markedU (-1 : ℝ) i).coeff k

private theorem marked_coeff_eq_zero {i k : ℕ} (hk : 3*(i+1)-2 < k) :
    (markedU (-1 : ℝ) i).coeff k = 0 := by
  have hpos : 0 < k := by omega
  rw [coeff_markedU_eq_markedAtSizeValue _ i k hpos]
  unfold Six.markedAtSizeValue
  apply Finset.sum_eq_zero
  intro A hA
  apply Finset.sum_eq_zero
  intro a ha
  have hle : a.card ≤ 3*(i+1)-2 := by
    rw [← Six.grid_card_eq]
    exact Finset.card_le_card ((Six.block_subset ha).trans (Finset.mem_powerset.mp hA))
  rw [if_neg (by omega)]

private theorem marked_degree_le (i : ℕ) : (markedU (-1 : ℝ) i).natDegree ≤ 3*(i+1)-2 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk => marked_coeff_eq_zero hk

theorem rowTail_eq_original (s i : ℕ) :
    rowTail s i = ∑ k ∈ Finset.Ioc s (3*(i+1)-2),
      Six.markedAtSize ℝ (Six.grid (i+1)) k := by
  let p := markedU (-1 : ℝ) i
  let b := 3*(i+1)-2
  let m := max s b
  have hm : p.natDegree < m+1 :=
    (marked_degree_le i).trans_lt (Nat.lt_succ_of_le (le_max_right s b))
  have hs : s+1 ≤ m+1 := Nat.succ_le_succ (le_max_left s b)
  have hsplit : (∑ k ∈ Finset.range (s+1), p.coeff k) +
      (∑ k ∈ Finset.Ico (s+1) (m+1), p.coeff k) =
      ∑ k ∈ Finset.range (m+1), p.coeff k :=
    Finset.sum_range_add_sum_Ico _ hs
  have hsum : p.eval 1 = ∑ k ∈ Finset.range (m+1), p.coeff k := by
    simpa using (eval_eq_sum_range' (p := p) hm (1 : ℝ))
  change p.eval 1 - ∑ k ∈ Finset.range (s+1), p.coeff k = _
  rw [hsum, ← hsplit, add_sub_cancel_left]
  calc
    _ = ∑ k ∈ Finset.Ioc s b, p.coeff k := by
      symm
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_Ico, Finset.mem_Ioc] at hk ⊢
        exact ⟨hk.1, Nat.lt_succ_of_le (hk.2.trans (le_max_right s b))⟩
      · intro k hk hnot
        simp only [Finset.mem_Ico, Finset.mem_Ioc] at hk hnot
        exact marked_coeff_eq_zero (by omega)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← Six.markedAtSizeValue_neg_one]
      exact coeff_markedU_eq_markedAtSizeValue _ _ _ (Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hk).1)

theorem rowTail_eq_difference {s i : ℕ} (h : 2*(i+1) ≤ s) :
    rowTail s i = (Six.poly s (i+1)).eval (-1) - (Free.poly (i+1)).eval (-1) := by
  rw [rowTail_eq_original, Six.eval_neg_one_sub_free_eq_marked_tail_of_length s (i+1) (by omega)]

#print axioms rowTail_eq_original
#print axioms rowTail_eq_difference

end CapRationalEndpoint
