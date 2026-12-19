import GaugeDefs

namespace Needle

theorem square_geom (i : ℕ) : (i : ℝ)^2 ≤ 4 * (3/2 : ℝ)^i := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    by_cases h : i < 5
    · obtain rfl|rfl|rfl|rfl|rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      all_goals norm_num
    · have h' : (5 : ℝ) ≤ i := by exact_mod_cast Nat.le_of_not_lt h
      rw [pow_succ (3/2:ℝ)]
      push_cast
      nlinarith

theorem count_le (n r : ℕ) : n ≤ 2 ^ (n^2 + r) := by
  have : n ≤ n^2 + r := by nlinarith
  exact this.trans (Nat.lt_two_pow_self).le

theorem deep {n M : ℕ} (hn : n ≤ M) (j : ℕ) : n*M ≤ 3^(M + j) := by
  have hsq : ∀ i : ℕ, i^2 ≤ 3^i := by
    intro i
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [pow_succ 3]
      rcases i with _|_|i
      · norm_num
      · norm_num
      · nlinarith only [ih, Nat.zero_le i, Nat.zero_le (i^2)]
  calc
    _ ≤ M^2 := by simpa [sq] using Nat.mul_le_mul_right M hn
    _ ≤ 3^M := hsq M
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem tail_far (i D : ℕ) (h : D ≤ i) (a : ℝ) (ha : 0 < a)
    (hd : 1 / (D:ℝ)^2 ≤ a) (hp : 0 < D) :
    3 ≤ 16 * a * (3/2:ℝ)^i := by
  have hd' : (1 : ℝ) ≤ a * D^2 := (div_le_iff₀ (by positivity)).mp hd
  have hdi : (D : ℝ)^2 ≤ (i : ℝ)^2 := by gcongr
  nlinarith only [hd', mul_le_mul_of_nonneg_left (hdi.trans (square_geom i)) ha.le]

theorem tail_near (i : ℕ) (a : ℝ) (ha : 0 < a) :
    ((i : ℝ)+1)*a ≤ 16 * a * (3/2:ℝ)^i := by
  have hpow : 1 ≤ (3/2:ℝ)^i := one_le_pow₀ (by norm_num)
  have h : (i : ℝ)+1 ≤ 16 * (3/2:ℝ)^i := by nlinarith [square_geom i]
  nlinarith only [mul_le_mul_of_nonneg_right h ha.le]

end Needle
