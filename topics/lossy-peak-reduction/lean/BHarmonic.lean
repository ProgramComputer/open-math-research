import BBase

/-! A harmonic bound for fractional increments, proved by rounding
the first increment to zero or one in the tail estimate. -/

noncomputable section
namespace Shaving
open Finset

def tailH (a : ℝ) (k : ℕ) := ∑ j ∈ range k, 1 / (a + (j : ℝ))

lemma tail_succ (a : ℝ) (k : ℕ) : tailH a (k+1) = 1/a + tailH (a+1) k := by
  unfold tailH
  rw [sum_range_succ', add_comm]
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  rw [← add_assoc, add_right_comm]

lemma harm_eq (k : ℕ) : harmonic k = tailH 1 k := by
  unfold harmonic tailH
  exact sum_congr rfl (fun i _ => by rw [add_comm])

lemma harm_pos {k : ℕ} (hk : 0 < k) : 1 ≤ harmonic k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [harm_eq, tail_succ, div_one]
  exact le_add_of_nonneg_right (sum_nonneg (fun i _ =>
    div_nonneg zero_le_one (add_nonneg (by norm_num) (Nat.cast_nonneg i))))

lemma harm_mono {j k : ℕ} (h : j ≤ k) : harmonic j ≤ harmonic k := by
  unfold harmonic
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ =>
    div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg i) zero_le_one))

private lemma inv_chord {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    1 / (x+u) ≤ (1-u)*(1/x) + u*(1/(x+1)) := by
  have hx1 : 0 < x+1 := by linarith
  have hxu : 0 < x+u := by linarith
  field_simp
  linarith [mul_nonneg hu (sub_nonneg.mpr hu')]

lemma harm_step (k : ℕ) {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u/a + tailH (a+u) k ≤ tailH a (k+1) := by
  have step : tailH (a+u) k ≤ (1-u) * tailH a k + u * tailH (a+1) k := by
    unfold tailH
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [add_right_comm a u, add_right_comm a 1]
    exact inv_chord (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg j)) hu hu'
  have m : tailH a k ≤ tailH a (k+1) := by
    unfold tailH
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (div_nonneg zero_le_one (add_nonneg ha.le (Nat.cast_nonneg k)))
  have b := mul_le_mul_of_nonneg_left m (sub_nonneg.mpr hu')
  rw [tail_succ] at b ⊢
  rw [show u/a = u * (1/a) by ring]
  linarith

/-- Each slot increases the next denominator by its weight. -/
lemma charge_sum (w : ℕ → ℝ) (s t : ℕ) (h : s ≤ t) (a : ℝ) (ha : 0 < a)
    (hw : ∀ j ∈ Ico s t, 0 ≤ w j ∧ w j ≤ 1) :
    ∑ j ∈ Ico s t, w j / (a + ∑ l ∈ Ico s j, w l) ≤ tailH a (t-s) := by
  induction h using Nat.decreasingInduction generalizing a with
  | self => simp [tailH]
  | @of_succ s h ih =>
    have hs := hw s (mem_Ico.mpr ⟨le_rfl, h⟩)
    have sub : ∀ j ∈ Ico (s+1) t, 0 ≤ w j ∧ w j ≤ 1 := by
      intro j hj
      exact hw j (mem_Ico.mpr ⟨le_trans (Nat.le_succ s) (mem_Ico.mp hj).1, (mem_Ico.mp hj).2⟩)
    rw [inc_bot _ h, show t-s = t-(s+1)+1 by omega]
    simp only [Ico_self, sum_empty, add_zero]
    refine le_trans (add_le_add le_rfl ?_) (harm_step _ ha hs.1 hs.2)
    refine le_trans ?_ (ih (a+w s) (add_pos_of_pos_of_nonneg ha hs.1) sub)
    apply le_of_eq
    refine sum_congr rfl fun j hj => ?_
    rw [inc_bot w (show s < j from (mem_Ico.mp hj).1), add_assoc]

end Shaving
