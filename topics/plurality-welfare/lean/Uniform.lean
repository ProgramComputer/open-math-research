import Counts

noncomputable section
namespace Vote

theorem gain {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 1) :
    delta m * reach p m 1 ≤ reach p m 1 - reach p m 2 + reach p m m := by
  cases m with
  | zero => omega
  | succ m =>
    have h0 : 0 < (m:ℝ)+1 := by positivity
    have e : delta (m+1)*reach p (m+1) 1 ≤ (1/2:ℝ)^m * p := by
      unfold delta
      rw [Nat.add_sub_cancel, Nat.cast_succ]
      have l := first_le hp h (m+1)
      rw [Nat.cast_succ] at l
      apply le_trans (mul_le_mul_of_nonneg_left l (by positivity))
      exact le_of_eq (by field_simp)
    apply e.trans
    rw [top_gap, all_success, pow_succ]
    rcases le_total (1/2:ℝ) p with H|H
    · exact le_add_of_nonneg_of_le (by have := sub_nonneg.mpr h; positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) H m) hp)
    · have s := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
        (show (1:ℝ)/2 ≤ 1-p by linarith) m
      have e0 := mul_le_mul_of_nonneg_right s hp
      have j : 0 ≤ (m:ℝ)*p*(1-p)^m := by have := sub_nonneg.mpr h; positivity
      linarith only [e0,j, mul_nonneg (pow_nonneg hp m) hp]

private theorem combine {n q T S B X Y d : ℝ}
    (nn : 0 < n) (qq : 0 ≤ q) (one : 1 ≤ n-q)
    (dd : 0 ≤ d) (tt : 0 ≤ T) (bb : 0 ≤ B)
    (a : d*T ≤ T-S+B)
    (f : q*T + (n-q)*B ≤ X) (g : Y ≤ q*T + (n-q)*S) (e : Y ≤ n*T) :
    (1+d/n)*(q/n)*Y ≤ X := by
  have z : 0 ≤ n-q := by linarith
  have z1 : 0 ≤ n-q-1 := by linarith
  have a1 := mul_le_mul_of_nonneg_left a (mul_nonneg qq z)
  have a2 := mul_nonneg (mul_nonneg qq z1) (mul_nonneg dd tt)
  have a3 := mul_nonneg (sq_nonneg (n-q)) bb
  have a4 : q*d*T ≤ n*X-q*Y := by
    linarith only [a1,a2,a3, mul_le_mul_of_nonneg_left f nn.le, mul_le_mul_of_nonneg_left g qq]
  apply (mul_le_mul_iff_right₀ (pow_pos nn 2)).mp
  calc
    n^2*((1+d/n)*(q/n)*Y) = n*q*Y + q*d*Y := by field_simp
    _ ≤ n^2*X := by
      linarith only [mul_le_mul_of_nonneg_left a4 nn.le,
        mul_le_mul_of_nonneg_left e (mul_nonneg qq dd)]


theorem improve (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (1+delta m/n)*baseline n m > baseline n m ∧
    ∀ (P : Profile n m), (∃ x, plurality P x) ∧
      ∀ x, plurality P x → safe P x ((1+delta m/n)*baseline n m) := by
  have nn : (2:ℝ) ≤ n := by exact_mod_cast hn
  have mm : (2:ℝ) ≤ m := by exact_mod_cast hm
  have np : 0 < (n:ℝ) := by linarith
  have mp : 0 < (m:ℝ) := by linarith
  have d : 0 < delta m := by unfold delta; positivity
  have d1 : delta m ≤ 1 := by
    apply (div_le_iff₀ mp).mpr
    have e := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := m-1)
    linarith
  have b : 0 < baseline n m := (div_pos one_pos np).trans_le (le_max_left _ _)
  have b1 : baseline n m ≤ 1/2 := max_le
    ((div_le_iff₀ np).mpr (by linarith)) ((div_le_iff₀ mp).mpr (by linarith))
  have g : 1 < 1+delta m/n := by linarith [div_pos d np]
  have g0 : 0 < 1+delta m/n := by linarith
  have g1 : 1+delta m/n ≤ 2 := by
    linarith [(div_le_iff₀ np).mpr (show delta m ≤ 1*n by linarith)]
  refine ⟨by nlinarith only [g,b], fun P =>
    ⟨winner P (by omega), ?_⟩⟩
  intro x hx
  apply safe_of_levels P x (mul_pos g0 b)
  intro y p hp h
  have f := lower P x hp h
  have e := cap P y hp h
  have t := (above_bounds P y hp h).1
  rcases (top_le P x).eq_or_lt with eq|lt
  · rw [eq] at f
    have a : (1+delta m/n)*baseline n m ≤ 1 := by nlinarith only [g1,b1,b]
    exact (mul_le_of_le_one_left t a).trans (by linarith only [f,e])
  have z := enough P (by omega) x hx
  have yx : (top P y:ℝ) ≤ top P x := by exact_mod_cast hx y
  have zd : (n:ℝ) ≤ m*(top P x:ℝ) := by exact_mod_cast z
  have one : (1:ℝ) ≤ top P x := by
    have q : 1 ≤ top P x := Nat.one_le_iff_ne_zero.mpr fun u => by
      rw [u, mul_zero] at z; omega
    exact_mod_cast q
  have w : baseline n m ≤ (top P x:ℝ) / n := by
    apply max_le ((div_le_div_iff_of_pos_right np).mpr one)
    exact (div_le_div_iff₀ mp np).mpr (by linarith only [zd])
  have a : 1 ≤ (n:ℝ) - top P x := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1 + top P x ≤ n by omega)
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w g0.le) t)
  refine combine np (Nat.cast_nonneg _) a d.le (bounds hp h m 1).1
    (bounds hp h m m).1 (gain (by omega : 1 ≤ m) hp h) f ?_ e
  linarith only [upper P y hp h, mul_nonneg (sub_nonneg.mpr yx)
    (sub_nonneg.mpr (order hp h m (by decide : 1 ≤ 2)))]

end Vote
end
