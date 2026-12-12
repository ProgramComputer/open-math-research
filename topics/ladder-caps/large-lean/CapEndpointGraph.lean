import CapEndpoint
import FreeRec

noncomputable section

open Polynomial
open scoped Classical

namespace CapRationalEndpoint

private theorem eval_nonneg_argument (s n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 < (Six.poly s n).eval t := by
  unfold Six.poly
  simp only [Polynomial.eval_finsetSum, eval_pow, eval_X]
  have hempty : (∅ : Six.Packing) ∈ Six.boards s n := by
    unfold Six.boards
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    simp [Six.Valid, Six.Small]
  have h := Finset.single_le_sum
    (fun p (_ : p ∈ Six.boards s n) => pow_nonneg ht p.card) hempty
  exact zero_lt_one.trans_le (by simpa using h)

theorem capped_eval_le_free (s n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (Six.poly s n).eval t ≤ (Free.poly n).eval t := by
  unfold Six.poly Free.poly
  simp only [Polynomial.eval_finsetSum, eval_pow, eval_X]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simpa only [Free.boards, Finset.mem_filter] using
      (show p ∈ (Six.grid n).powerset.powerset ∧ Six.Valid p from by
        simp only [Six.boards, Finset.mem_filter] at hp
        exact ⟨hp.1, hp.2.1⟩)
  · intro p _ _
    exact pow_nonneg ht p.card

private theorem row_eval_one (n : ℕ) :
    (Free.row n).empty.eval 1 = 8^n ∧ (Free.row n).single.eval 1 = 8^n ∧
    (Free.row n).separate.eval 1 = 8^n ∧ (Free.row n).joined.eval 1 = 8^n := by
  induction n with
  | zero => simp [Free.row]
  | succ n ih =>
    obtain ⟨he, hs, ht, hj⟩ := ih
    simp only [Free.row, Free.advance, eval_add, eval_mul, eval_pow, eval_X, eval_one,
      one_pow, he, hs, ht, hj, pow_succ]
    norm_num <;> (repeat' constructor) <;> ring

theorem capped_eval_one_le (s : ℕ) {n : ℕ} (hn : 0 < n) :
    (Six.poly s n).eval 1 ≤ 8^n/4 := by
  cases n with
  | zero => omega
  | succ n =>
    apply (capped_eval_le_free s (n+1) zero_le_one).trans
    rw [Free.poly_row, eval_add, (row_eval_one n).1, (row_eval_one n).2.2.2, pow_succ]
    ring_nf
    exact le_rfl

private theorem rung_mem_grid {i n : ℕ} (hi : i < n) : Six.rung i ∈ Six.grid n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · have h : i = 0 := by omega
      simp [h, Six.grid]
    · rw [Six.grid]
      by_cases h : i = n+1
      · simp [h]
      · exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ih (by omega))))

private theorem rung_injective : Function.Injective (fun i : ℕ => ({Six.rung i} : Six.Piece)) := by
  intro i j h
  have he : Six.rung i = Six.rung j := Finset.singleton_inj.mp h
  exact congrArg (fun e : Six.Edge => e.1.1) he

private def rungPacking (n : ℕ) : Six.Packing := (Finset.range n).image fun i => {Six.rung i}

private theorem rungPacking_card (n : ℕ) : (rungPacking n).card = n := by
  simp [rungPacking, Finset.card_image_of_injective _ rung_injective]

private theorem rung_site_col {i : ℕ} {v : Six.Site} (h : Six.usesSite {Six.rung i} v) :
    v.1 = i := by
  obtain ⟨e, he, hv⟩ := h
  simp only [Finset.mem_singleton] at he
  subst e
  rcases hv with h | h <;> rw [← h] <;> rfl

private theorem rungPacking_mem {s n : ℕ} (hs : 1 ≤ s) : rungPacking n ∈ Six.boards s n := by
  simp only [Six.boards, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr
      (rung_mem_grid (Finset.mem_range.mp hi)))
  constructor
  · constructor
    · intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact Six.Connected.one _
    · intro a ha b hb hm
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨v, hvi, hvj⟩ := hm
      rw [← rung_site_col hvi, ← rung_site_col hvj]
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    simpa using hs

private theorem coeff_capped_le_free (s n k : ℕ) :
    (Six.poly s n).coeff k ≤ (Free.poly n).coeff k := by
  unfold Six.poly Free.poly
  simp only [finsetSum_coeff]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Free.boards, Finset.mem_filter]
    simp only [Six.boards, Finset.mem_filter] at hp
    exact ⟨hp.1, hp.2.1⟩
  · intro p _ _
    rw [coeff_X_pow]
    split <;> positivity

theorem capped_degree {s n : ℕ} (hs : 1 ≤ s) : (Six.poly s n).natDegree = n := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have hfree : (Free.poly n).coeff k = 0 := coeff_eq_zero_of_natDegree_lt ((Free.degree_le n).trans_lt hk)
    apply le_antisymm ((coeff_capped_le_free s n k).trans hfree.le)
    rw [Six.poly, finsetSum_coeff]
    exact Finset.sum_nonneg fun p _ => by rw [coeff_X_pow]; split <;> positivity
  · apply le_natDegree_of_ne_zero
    rw [Six.poly, finsetSum_coeff]
    have h := Finset.single_le_sum
      (fun p (_ : p ∈ Six.boards s n) =>
        show 0 ≤ ((X : ℝ[X])^p.card).coeff n by rw [coeff_X_pow]; split <;> positivity)
      (rungPacking_mem hs (n := n))
    rw [rungPacking_card, coeff_X_pow] at h
    exact (zero_lt_one.trans_le (by simpa using h)).ne'

/-- For the original capped ladder enumerator the endpoint estimate needs the cap, length,
real splitting and the six positive evaluation bounds. -/
theorem capped_endpoint_of_evaluations (s n : ℕ) (hn : 107 ≤ n)
    (hcap : 1 ≤ s) (hs : (Six.poly s n).Splits)
    (h_two : C_two*L_two^n ≤ (Six.poly s n).eval 2)
    (h_half : C_half*L_half^n ≤ (Six.poly s n).eval (1/2))
    (h_three : (Six.poly s n).eval 3 ≤ C_three*L_three^n)
    (h_third : (Six.poly s n).eval (1/3) ≤ C_third*L_third^n)
    (h_four : C_four*L_four^n ≤ (Six.poly s n).eval 4)
    (h_quarter : C_quarter*L_quarter^n ≤ (Six.poly s n).eval (1/4)) :
    |(Six.poly s n).eval (-1)| ≤ (37/10 : ℝ)^n / 4 := by
  have hd := capped_degree hcap (n := n)
  have hneg (r : ℝ) (hr : r ∈ (Six.poly s n).roots) : r < 0 := by
    by_contra h
    have hz := isRoot_of_mem_roots hr
    exact (eval_nonneg_argument s n (not_lt.mp h)).ne' hz
  have h := endpoint_of_evaluations hs hneg
    (by simpa only [hd] using hn) (fun _ ht => eval_nonneg_argument s n ht.le)
  simp only [hd] at h
  exact h (capped_eval_one_le s (by omega)) h_two h_half h_three h_third h_four h_quarter

#print axioms capped_endpoint_of_evaluations

end CapRationalEndpoint
