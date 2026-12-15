import KtNetwork

/-! Explicit estimates for the per-round and cumulative communication bounds. -/
namespace Split

/-- From 256 onward the fourth power grows by a factor of at most
$(101/100)^4$ in one step. -/
private theorem exp_dominates (n : ℕ) (hn : 256 ≤ n) :
    2048 * ((n : ℝ) + 2)^4 < (6/5 : ℝ)^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
    have step : (n : ℝ) + 1 + 2 ≤ 101/100 * (n + 2) := by linarith
    rw [Nat.cast_succ, pow_succ (6/5 : ℝ)]
    calc
      _ ≤ 2048 * (101/100 * ((n : ℝ) + 2))^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) step 4) (by norm_num)
      _ = (2048 * ((n : ℝ) + 2)^4) * (101/100 : ℝ)^4 := by rw [mul_pow]; ring
      _ ≤ (2048 * ((n : ℝ) + 2)^4) * (6/5 : ℝ) :=
        mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ < _ := mul_lt_mul_of_pos_right ih (by norm_num)

/-- Eight rounds of exponential growth offset both factors of one half per
communication and still leave a growth factor of six fifths per round. -/
theorem grows : ∃ n₀ : ℕ, ∀ n q : ℕ, n₀ ≤ n → 8*q ≤ n →
    2*((n : ℝ)+2) < (1/2 : ℝ)^q * (1/2 : ℝ)^q * (3/2 : ℝ)^n /
      (1024*((n : ℝ)+2)^3) := by
  refine ⟨256, ?_⟩
  intro n q hn hq
  have h4 : (4 : ℝ)^q ≤ (5/4 : ℝ)^n := by
    calc
      _ ≤ ((5/4 : ℝ)^8)^q := pow_le_pow_left₀ (by norm_num) (by norm_num) q
      _ = (5/4 : ℝ)^(8*q) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hq
  apply (lt_div_iff₀ (by positivity)).2
  calc
    _ = 2048 * ((n : ℝ) + 2)^4 := by ring
    _ < (6/5 : ℝ)^n := exp_dominates n hn
    _ = (1/2 : ℝ)^q * (1/2 : ℝ)^q * (4^q * (6/5 : ℝ)^n) := by
      rw [← mul_assoc, ← mul_pow, ← mul_pow]
      norm_num
    _ ≤ (1/2 : ℝ)^q * (1/2 : ℝ)^q * ((5/4 : ℝ)^n * (6/5 : ℝ)^n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity)
    _ = _ := by rw [← mul_pow (5/4 : ℝ)]; norm_num

/-- The increment of $T^2$ is at most $16 q(T)$ after the exceptional prefix.
Doubling the prefix length suffices to absorb its contribution. -/
theorem total_growth (q : ℕ → ℕ) (h : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → n < 8*q n) :
    ∃ N : ℕ, ∀ T : ℕ, N ≤ T → T^2 ≤ 64 * ∑ i ∈ Finset.range T, q i := by
  obtain ⟨n₀, hq⟩ := h
  have bound (T : ℕ) (hT : n₀ ≤ T) :
      T^2 ≤ n₀^2 + 16 * ∑ i ∈ Finset.range T, q i := by
    induction T, hT using Nat.le_induction with
    | base => omega
    | succ t ht ih =>
      have := hq t ht
      rw [Finset.sum_range_succ, show (t+1)^2 = t^2 + 2*t + 1 by ring]
      omega
  refine ⟨2*n₀, ?_⟩
  intro T hT
  have := bound T (by omega)
  have : 4*n₀^2 ≤ T^2 := by
    rw [show 4*n₀^2 = (2*n₀)*(2*n₀) by ring, pow_two]
    exact Nat.mul_le_mul hT hT
  omega

end Split
