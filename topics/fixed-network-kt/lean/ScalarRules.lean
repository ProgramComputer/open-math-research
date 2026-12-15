import ScalarKT

namespace Gossip

theorem F_zero : F 0 0 = 1 := by
  simp only [F, Nat.cast_zero, pow_zero, zero_add, add_zero, sub_zero,
    Real.Gamma_one_half_eq, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul]
  rw [← sq, Real.sq_sqrt Real.pi_pos.le, div_self Real.pi_pos.ne']

theorem F_pos (n : ℕ) {s : ℝ} (hs : |s| ≤ n) : 0 < F n s := by
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  have h₁ := Real.Gamma_pos_of_pos (show 0 < ((n:ℝ)+1+s)/2 by linarith)
  have h₂ := Real.Gamma_pos_of_pos (show 0 < ((n:ℝ)+1-s)/2 by linarith)
  unfold F
  positivity

theorem F_plus (n : ℕ) {s : ℝ} (hs : |s| ≤ n) : F (n+1) (s+1) = F n s + h n s := by
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  unfold h F
  rw [Nat.cast_succ,
      show ((n:ℝ)+1+1+(s+1))/2 = ((n:ℝ)+1+s)/2 + 1 by ring,
      show ((n:ℝ)+1+1-(s+1))/2 = ((n:ℝ)+1-s)/2 by ring,
      Real.Gamma_add_one (show ((n:ℝ)+1+s)/2 ≠ 0 by linarith),
      Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

theorem F_minus (n : ℕ) {s : ℝ} (hs : |s| ≤ n) : F (n+1) (s-1) = F n s - h n s := by
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  unfold h F
  rw [Nat.cast_succ,
      show ((n:ℝ)+1+1+(s-1))/2 = ((n:ℝ)+1+s)/2 by ring,
      show ((n:ℝ)+1+1-(s-1))/2 = ((n:ℝ)+1-s)/2 + 1 by ring,
      Real.Gamma_add_one (show ((n:ℝ)+1-s)/2 ≠ 0 by linarith),
      Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

end Gossip
