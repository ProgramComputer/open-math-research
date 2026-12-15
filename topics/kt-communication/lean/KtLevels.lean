import KtWitness

/-! Estimates for the potential along the diagonal and at even returns to zero. -/
namespace Split

/-- Each upward step on the diagonal after the first multiplies the
potential by at least three halves. -/
theorem diag_growth {F : K} (h : Rules F) (n : ℕ) :
    (3/2 : ℝ)^n ≤ F (n+2) ((n : ℝ)+2) := by
  induction n with
  | zero =>
    have h₁ := h.up 0 0 le_rfl (by simp)
    have h₂ := h.up 1 1 (by norm_num) (by simp)
    norm_num [h.one] at h₁
    norm_num [h₁] at h₂
    norm_num
    linarith
  | succ n ih =>
    have hx : (n : ℝ) + 2 ≤ ↑(n+2 : ℕ) := by simp
    have hf := h.pos (n+2) (by positivity) hx
    have ratio : F (n+2) ((n : ℝ)+2) / 2 ≤
        ((n : ℝ)+2) * F (n+2) ((n : ℝ)+2) / (↑(n+2 : ℕ)+1) := by
      apply (le_div_iff₀ (by positivity)).2
      push_cast
      linarith only [mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) hf.le]
    rw [Nat.cast_succ, show (n : ℝ) + 1 + 2 = n + 2 + 1 by ring,
        show n.succ + 2 = n + 2 + 1 by omega,
        h.up (n+2) _ (by positivity) hx, pow_succ]
    linarith only [ih, ratio]

/-- One step up from zero preserves the potential and the return step
subtracts a nonnegative amount. -/
theorem fair_end {F : K} (h : Rules F) (m : ℕ) : F (m+m) 0 ≤ 1 := by
  induction m with
  | zero => simp [h.one]
  | succ m ih =>
    have h₁ := h.up (m+m) 0 le_rfl (by positivity)
    simp only [zero_add, zero_mul, zero_div, add_zero] at h₁
    have hx : (1 : ℝ) ≤ ↑(m+m+1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 (m+m)
    have h₂ := h.down (m+m+1) 1 zero_le_one hx
    rw [sub_self, one_mul] at h₂
    have hp := h.pos (m+m+1) zero_le_one hx
    rw [show m.succ + m.succ = m+m+1+1 by omega, h₂]
    exact (sub_le_self _ (div_nonneg hp.le (by positivity))).trans (h₁.le.trans ih)

/-- An upward diagonal step multiplies the potential by at most two. -/
theorem previous_half {F : K} (h : Rules F) (m : ℕ) :
    F (m+1) ((m : ℝ)+1) ≤ 2 * F m m := by
  have hp := h.pos m (Nat.cast_nonneg m) le_rfl
  have ratio : (m : ℝ) * F m m / (m+1 : ℝ) ≤ F m m := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  rw [h.up m _ (by positivity) le_rfl]
  linarith

end Split
