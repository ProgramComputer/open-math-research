import Counts

noncomputable section
namespace Vote
variable {n m : ℕ}

/-- When a success is rare, the first rank has probability at least p
and every lower rank has probability at most m² p². -/
theorem necessary {P : Profile n m} {x : Fin m} {c : ℝ} (hc : 0 ≤ c)
    (f : safe P x c) (y : Fin m) :
    c*(top P y:ℝ) ≤ top P x := by
  by_contra! he
  let d := c*(top P y:ℝ) - (top P x:ℝ)
  let K := (n:ℝ) * (m:ℝ)^2
  have dp : 0 < d := sub_pos.mpr he
  have K0 : 0 ≤ K := by unfold K; positivity
  let p := min 1 (d/(K+1))
  have hp : 0 < p := by unfold p; positivity
  have h : p ≤ 1 := min_le_left _ _
  have e : p * (K+1) ≤ d := (le_div_iff₀ (by linarith : 0 < K+1)).mp (min_le_right _ _)
  have w := f (coin p hp.le h) y
  rw [coin_score,coin_score] at w
  have hl : (top P y:ℝ)*reach p m 1 ≤ above P y p := by
    apply le_trans _ (lower P y hp.le h)
    exact le_add_of_nonneg_right (mul_nonneg
      (sub_nonneg.mpr (by exact_mod_cast top_le P y)) (bounds hp.le h _ _).1)
  have hu : above P x p ≤ (top P x:ℝ)*reach p m 1 + K*p^2 := by
    apply (upper P x hp.le h).trans
    unfold K
    linarith only [mul_le_mul_of_nonneg_left (second_le hp.le h m) (Nat.cast_nonneg n),
      mul_nonneg (Nat.cast_nonneg (top P x)) (bounds hp.le h m 2).1]
  have b : d*reach p m 1 ≤ K*p^2 := by
    unfold d
    linarith only [mul_le_mul_of_nonneg_left hl hc, w, hu]
  have mm : 1 ≤ m := by have := x.isLt; omega
  have a := mul_le_mul_of_nonneg_left (first_ge hp.le h mm) dp.le
  linarith only [a,b, mul_le_mul_of_nonneg_left e hp.le,sq_pos_of_pos hp]

end Vote
end
