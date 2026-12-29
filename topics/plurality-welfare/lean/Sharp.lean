import Tails

noncomputable section
namespace Vote

theorem sharp (n : ℕ) (hn : 2 ≤ n) (c : ℝ) (hc : 1 / (n:ℝ) < c) :
    ∃ M > n, ∀ m ≥ M, ∃ P : Profile n m, ∀ x, ¬safe P x c := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have cp := (div_pos one_pos np).trans hc
  have a := (div_lt_iff₀ np).mp hc
  have h : 0 < (n:ℝ)*(c+1)*2^n := by positivity
  obtain ⟨N,e⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr a) h)
    (by norm_num : (3/4:ℝ) < 1)
  refine ⟨n+1+N, by omega, ?_⟩
  intro m bound
  have hm : n < m := by omega
  have small : (n:ℝ)*(c+1)*err n m < c*n-1 := by
    have f := (lt_div_iff₀ h).mp (lt_of_le_of_lt
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
        (by omega : N ≤ m)) e)
    unfold err
    linarith only [f]
  refine ⟨block hm,?_⟩
  intro x safeX
  have hx : x.val < n := by
    by_contra g
    have t := necessary cp.le safeX ⟨0,by omega⟩
    rw [first_count, first_count, ite_eq_right g, ite_eq_left (by dsimp; omega)] at t
    norm_num at t
    exact (not_lt_of_ge t) cp
  have w := safeX (coin (1/2) (by norm_num) (by norm_num)) ⟨n,hm⟩
  rw [coin_score,coin_score] at w
  linarith only [w,small,private_cap hm x hx,
    mul_le_mul_of_nonneg_left (common_floor hm hn) cp.le]

end Vote
end
