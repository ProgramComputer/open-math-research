import KtGamma
import KtWitness

/-! Discharge all model inequalities for the original KT potential. -/
namespace Split

theorem kt_rules : Rules pot := by
  refine ⟨?_, ?_, pot_mono, pot_shift, ?_, ?_⟩
  · simp only [pot, Nat.cast_zero, pow_zero, zero_add, add_zero, sub_zero,
      Real.Gamma_one_half_eq, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul]
    rw [← sq, Real.sq_sqrt Real.pi_pos.le, div_self Real.pi_pos.ne']
  · intro t x hx ht
    have h₁ := Real.Gamma_pos_of_pos (show 0 < ((t:ℝ)+1+x)/2 by linarith)
    have h₂ := Real.Gamma_pos_of_pos (show 0 < ((t:ℝ)+1-x)/2 by linarith)
    unfold pot
    positivity
  · intro t x hx ht
    unfold pot
    rw [Nat.cast_succ,
        show ((t:ℝ)+1+1+(x+1))/2 = ((t:ℝ)+1+x)/2 + 1 by ring,
        show ((t:ℝ)+1+1-(x+1))/2 = ((t:ℝ)+1-x)/2 by ring,
        Real.Gamma_add_one (show ((t:ℝ)+1+x)/2 ≠ 0 by linarith),
        Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  · intro t x hx ht
    unfold pot
    rw [Nat.cast_succ,
        show ((t:ℝ)+1+1+(x-1))/2 = ((t:ℝ)+1+x)/2 by ring,
        show ((t:ℝ)+1+1-(x-1))/2 = ((t:ℝ)+1-x)/2 + 1 by ring,
        Real.Gamma_add_one (show ((t:ℝ)+1-x)/2 ≠ 0 by linarith),
        Nat.factorial_succ, pow_succ]
    push_cast
    field_simp

end Split
