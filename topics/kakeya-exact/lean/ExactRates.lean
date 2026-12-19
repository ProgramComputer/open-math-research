import ExactBase

/-! Grouping without any doubling assumption on the dimension function. -/

noncomputable section
namespace ExactGauge

theorem depth_pos (j : ℕ) : 0 < depth j := by unfold depth; positivity

theorem top_pos (j : ℕ) : 0 < top j := by unfold top; positivity

theorem bot_pos (j : ℕ) : 0 < bot j := by unfold bot meshes; positivity

theorem top_succ (j : ℕ) : top (j+1) = bot j := by
  unfold top bot meshes depth
  rw [pow_succ 3, show 3 * (3^j * 3) = 9 * 3^j by ring]

theorem top_anti : Antitone top := by
  intro i j hij
  unfold top depth
  gcongr
  norm_num

theorem top_small (δ : ℝ) (hδ : 0 < δ) : ∃ n, top n < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have h : n < 2 ^ (3 * depth n) := by
    have := Nat.lt_two_pow_self (n := 3 * depth n)
    have hn' : n < depth n := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
    omega
  refine ⟨n, ?_⟩
  have hn' : (n:ℝ) < 2 ^ (3 * depth n) := by exact_mod_cast h
  exact (div_lt_iff₀ (by positivity)).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp (hn.trans hn'))

theorem in_band (d : ℝ) (j : ℕ) (hd : 0 < d) (hu : d ≤ top j) :
    ∃ k : ℕ, j ≤ k ∧ bot k ≤ d ∧ d ≤ top k := by
  obtain ⟨n, hn⟩ := top_small d hd
  induction n with
  | zero => exact (hn.not_ge (hu.trans (top_anti (Nat.zero_le _)))).elim
  | succ n ih =>
    by_cases h : top n < d
    · exact ih h
    · have : j ≤ n := by
        by_contra! hj
        exact hn.not_ge (hu.trans (top_anti hj))
      exact ⟨n, this, by rw [← top_succ]; exact hn.le, le_of_not_gt h⟩

end ExactGauge
