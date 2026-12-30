import Decay

noncomputable section
namespace Mixing
open Finset

variable {a b r c : ℝ}

lemma residuals (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : a ≤ r) (hr' : b ≤ r)
    (hr1 : r ≤ 1) (hp : 0 ≤ c) (hc : c*(r-b) = 1)
    (k : ℕ) (w : Policy) (i : ℕ) :
    |remW a b k w i| ≤ (1+c)*r^k ∧ |totalW a b k w i| ≤ (1+c+c*c)*r^k := by
  have h1 := hr.trans hr1
  have h2 := hr'.trans hr1
  have h := unit_path ha h1 hb h2 w i
  obtain ⟨p, d, _⟩ := stats ha hb hr hr' hp hc k (count w i k)
  have e : |remW a b k w i| ≤ (1+c)*r^k := by
    unfold remW
    rw [mul_comm _ (bit w (i+k))]
    apply (drop_factor (x:=bit w (i+k)) (by unfold bit; split <;> norm_num)
      (by unfold bit; split <;> norm_num) _).trans
    refine (abs_add_le _ _).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add
      ((drop_factor (sub_nonneg.mpr h.2) (show 1-run a b 0 w i ≤ 1 by linarith) _).trans p)
      ((drop_factor (mul_nonneg hb (sub_nonneg.mpr h1))
        (show b*(1-a) ≤ 1 by linarith [mul_nonneg hb ha]) _).trans d)
  refine ⟨e, ?_⟩
  rw [totalW, add_mul (1+c)]
  apply (abs_add_le _ _).trans
  apply add_le_add e
  apply (drop_factor (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))
    (by
      simpa using mul_le_mul (show 1-a ≤ 1 by linarith) (show 1-b ≤ 1 by linarith)
        (sub_nonneg.mpr h2) zero_le_one) _).trans
  unfold Wcost
  apply (stats ha hb hr hr' hp hc (k+1) _).2.2.trans
  rw [pow_succ, ← mul_assoc c c]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg (hb.trans hr') k) hr1)
    (mul_self_nonneg _)

lemma small_power (hr : 0 < r) (hr1 : r < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℕ, r^k < ε := by
  have h := one_lt_inv₀ hr |>.mpr hr1
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1/ε) h
  rw [inv_pow, one_div, inv_lt_inv₀ he (pow_pos hr _)] at hk
  exact ⟨k, hk⟩

end Mixing
end
