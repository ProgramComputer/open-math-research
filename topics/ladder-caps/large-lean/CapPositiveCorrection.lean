import MarkedCompression
import LadderMarkCoefficients
import CapMarkedGrowth

noncomputable section

open Polynomial LadderMark CapMarkedGrowth

namespace CapPositiveCorrection

private theorem coeff_nonnegative {t : ℝ} (ht : 0 ≤ t) (n k : ℕ) :
    0 ≤ (markedU t n).coeff k := by
  have local_nonneg (n : ℕ) (s : Stage) (k : ℕ) : 0 ≤ rowC t n s k := by
    induction n generalizing s k with
    | zero =>
      unfold rowC
      apply List.sum_nonneg
      intro a ha
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
      split <;> positivity
    | succ n ih =>
      unfold rowC
      apply List.sum_nonneg
      intro a ha
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
      apply List.sum_nonneg
      intro a ha
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
      split
      · exact mul_nonneg (pow_nonneg ht _) (ih _ _)
      · exact le_rfl
  rw [coeff_markedU]
  unfold markedC
  apply List.sum_nonneg
  intro a ha
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
  apply List.sum_nonneg
  intro a ha
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (pow_nonneg ht _) (local_nonneg _ _ _)

private theorem literal_eval (t : ℝ) (B : Six.Piece) (k : ℕ) :
    (Six.markedAtSizeValue (X : ℝ[X]) B k).eval t = Six.markedAtSizeValue t B k := by
  unfold Six.markedAtSizeValue
  simp only [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  split <;> simp_all

private theorem poly_loss (s n : ℕ) (t : ℝ) (h : (Six.grid (n+1)).card < 2*(s+1)) :
    (Free.poly (n+1)).eval t - (Six.poly s (n+1)).eval t =
      t * ∑ k ∈ Finset.Ioc s (Six.grid (n+1)).card, (markedU t n).coeff k := by
  rw [Six.poly_eq_free_sub_marked_tail _ _ h, eval_sub, eval_mul, eval_X, eval_finsetSum,
    sub_sub_cancel]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [literal_eval, coeff_markedU_eq_markedAtSizeValue t n k]
  exact Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hk).1

private theorem sum_le_eval {p : ℝ[X]} {u : ℝ} (hu : 0 ≤ u)
    (hp : ∀ k, 0 ≤ p.coeff k) (S : Finset ℕ) :
    ∑ k ∈ S, p.coeff k * u^k ≤ p.eval u := by
  rw [eval_eq_sum, sum_def]
  calc
    _ ≤ ∑ k ∈ S ∪ p.support, p.coeff k * u^k :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun k _ _ => mul_nonneg (hp k) (pow_nonneg hu _))
    _ = _ := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro k _ hk
      rw [notMem_support_iff.mp hk, zero_mul]

theorem loss_le_weighted (s n : ℕ) {t u : ℝ} (ht : 0 ≤ t) (hu : 1 ≤ u)
    (hs : 2*(n+1) ≤ s) :
    (Free.poly (n+1)).eval t - (Six.poly s (n+1)).eval t ≤
      t * ((markedU t n).eval u / u^s) := by
  have hcard : (Six.grid (n+1)).card < 2*(s+1) := by
    rw [Six.grid_card_succ]
    omega
  rw [poly_loss s n t hcard]
  apply mul_le_mul_of_nonneg_left _ ht
  apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le hu) _)).mpr
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum ?_).trans
    (sum_le_eval (zero_le_one.trans hu) (coeff_nonnegative ht n)
      (Finset.Ioc s (Six.grid (n+1)).card))
  intro k hk
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hu (Finset.mem_Ioc.mp hk).1.le) (coeff_nonnegative ht n k)

private theorem loss_scale {t u l L C d : ℝ} {n s : ℕ} (hs : 2*n ≤ s) (hn : 107 ≤ n)
    (ht : 0 ≤ t) (hu : 1 ≤ u) (hl : 0 < l) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hr : L/(u^2*l) ≤ 1) (hd : t*C*(L/(u^2*l))^107 ≤ d) :
    t * (C*L^n/u^s) ≤ d*l^n := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hu_le := pow_le_pow_right₀ hu hs
  calc
    _ ≤ t * (C*L^n/u^(2*n)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hu0 _) hu_le) ht
    _ = (t*C*(L/(u^2*l))^n)*l^n := by
      rw [div_pow, mul_pow, ← pow_mul]
      field_simp
    _ ≤ d*l^n := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hl.le _)
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) hr hn) (mul_nonneg ht hC)).trans hd

theorem capped_lower_from_weights {s n : ℕ} {t u l L C d c : ℝ}
    (hs : 2*(n+1) ≤ s) (hn : 107 ≤ n+1)
    (ht : 0 ≤ t) (hu : 1 ≤ u) (hl : 0 < l) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hr : L/(u^2*l) ≤ 1) (hd : t*C*(L/(u^2*l))^107 ≤ d)
    (hmark : (markedU t n).eval u ≤ C*L^(n+1))
    (hfree : (c+d)*l^(n+1) ≤ (Free.poly (n+1)).eval t) :
    c*l^(n+1) ≤ (Six.poly s (n+1)).eval t := by
  have h := loss_le_weighted s n ht hu hs
  have hw := mul_le_mul_of_nonneg_left
    ((div_le_div_iff_of_pos_right (pow_pos (zero_lt_one.trans_le hu) s)).mpr hmark) ht
  have hloss := (h.trans hw).trans (loss_scale hs hn ht hu hl hL hC hr hd)
  rw [add_mul] at hfree
  linarith

#print axioms capped_lower_from_weights

end CapPositiveCorrection
