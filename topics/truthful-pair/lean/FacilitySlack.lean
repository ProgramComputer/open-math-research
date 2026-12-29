import Coefficients

/-! Upper bounds on the mixed-approval weights, valid for real counts. -/
noncomputable section
namespace TwoFacility

set_option maxHeartbeats 900000

def allowance (n c d : ℝ) := 4 * n + 2 + 20 * c + 3 * c ^ 2 + d ^ 2

private lemma allowance_aux (n c d : ℝ) (hn : 6 ≤ n) (hc : 0 ≤ c) :
    (2 * n + 1) * (2 * n ^ 2 + 7 * c * n + 6 * c ^ 2 + 2 * d ^ 2 + 12 * c) ≤
    allowance n c d * n ^ 2 := by
  have h : 6 * n ≤ n ^ 2 := by nlinarith
  have h₁ : 0 ≤ 6 * n ^ 2 - 31 * n - 12 := by linarith
  have h₂ : 0 ≤ 3 * n ^ 2 - 12 * n - 6 := by linarith
  have h₃ : 0 ≤ n ^ 2 - 4 * n - 2 := by linarith
  unfold allowance
  linarith only [mul_nonneg hc h₁, mul_nonneg (sq_nonneg c) h₂, mul_nonneg (sq_nonneg d) h₃]

lemma allowance_le {n : ℕ} (hn : 6 ≤ n) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hn' : (n : ℝ) = a + b + c) :
    (3 / 2 - halfFactor n) * mass a b c ≤ allowance (a + b + c) c (a - b) := by
  have h6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have hw : 0 ≤ mass a b c := by unfold mass serialWeight pairWeight; positivity
  refine (mul_le_mul_of_nonneg_right (half_shortfall (n := n) (by omega)) hw).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hp)]
  have h := allowance_aux n c (a - b) h6 hc
  rw [hn'] at h ⊢
  unfold mass serialWeight pairWeight
  linarith only [h]

private lemma saved_charge (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c) :
    4 * (a + b) - 4 * |a - b| ≤ 4 * a + 4 * b * (b + 2 * c) / (a + c) := by
  have hp : 0 < a + c := by linarith
  rw [add_comm (4 * a), ← sub_le_iff_le_add, le_div_iff₀ hp]
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [sq_nonneg (a - b), mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ c by linarith),
      mul_nonneg hb (show 0 ≤ c by linarith)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a + c by linarith),
      mul_nonneg (sub_nonneg.mpr h) hb, mul_nonneg hb (show 0 ≤ c by linarith)]

lemma singleton_slack (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 1 ≤ c) (hn : 6 ≤ a + b + c) :
    allowance (a + b + c) c (a - b) ≤ 3 / 2 * mass a b c - singletonCol a b c := by
  have hp : 0 < a + c := by linarith
  have he :
      3 / 2 * mass a b c - singletonCol a b c =
      2 * (a - b) ^ 2 + c * (a + b + c) / 2 + 6 * c ^ 2 + 26 * c +
      (4 * a + 4 * b * (b + 2 * c) / (a + c)) := by
    unfold mass singletonCol serialWeight pairWeight
    field_simp
    ring
  rw [he]
  have hsq : 4 * |a - b| ≤ (a - b) ^ 2 + 4 := by
    nlinarith only [sq_nonneg (|a - b| - 2), sq_abs (a - b)]
  unfold allowance
  nlinarith only [saved_charge a b c ha hb hc, hsq, hc, hn,
    mul_le_mul hc hn (by norm_num : (0:ℝ) ≤ 6) (show 0 ≤ c by linarith)]

private lemma quadratic (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ 11 / 4 * a ^ 2 + 1 / 4 * b ^ 2 - a * b - 35 / 4 * a + 7 / 4 * b + 21 / 2
    := by
  rcases le_total b a with h | h
  · have hprod : 0 ≤ (a - b) * (3 * a - b) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hb, hprod, sq_nonneg (16 * a - 35)]
  · nlinarith only [h, sq_nonneg (b - 2 * a), sq_nonneg (a - 2)]

lemma double_slack (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 1 ≤ c) :
    allowance (a + b + c) c (a - b) ≤ 3 / 2 * mass a b c - doubleCol a b c := by
  have hp : 0 < a + c := by linarith
  have he : 3 / 2 * mass a b c - doubleCol a b c - allowance (a + b + c) c (a - b) =
      11 / 4 * a ^ 2 + 1 / 4 * b ^ 2 - a * b + 9 / 4 * a * c + 7 / 4 * b * c +
      9 / 2 * c ^ 2 - 11 * a - 4 * c + 10 +
      (4 * b * (b + 2 * c) / (a + c) - (4 * b - a - c)) := by
    unfold mass doubleCol allowance serialWeight pairWeight
    field_simp
    ring
  have ht : 4 * b - a - c ≤ 4 * b * (b + 2 * c) / (a + c) := by
    rw [le_div_iff₀ hp]
    nlinarith only [sq_nonneg (2 * b - (a + c)), mul_nonneg hb (show 0 ≤ c by linarith)]
  rw [← sub_nonneg, he]
  nlinarith only [ht, quadratic a b ha hb, hc, mul_le_mul_of_nonneg_left hc ha,
    mul_le_mul_of_nonneg_left hc hb, sq_nonneg (c - 1)]

end TwoFacility
end
