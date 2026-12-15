import KtQuestion
import KtRules
import KtCombine
import KtGrowth

namespace Split

theorem finite_bound : FiniteBound := by
  intro n B
  obtain ⟨l,g,hw⟩ := fixed_stream kt_rules n B
  refine ⟨l,g,fun q => ⟨(hw q).1,fun hq => ?_⟩⟩
  apply le_trans _ ((hw q).2 hq)
  have hh := sharp_diag kt_rules (n+2)
  push_cast at hh ⊢
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hh
    (show (0:ℝ) ≤ (1/2)^B * (1/2)^B * (1024 * ((n:ℝ)+2)^3) by positivity)
  linarith only [hmul]

theorem necessary (q : ℕ → ℕ) (h : Sublinear q) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → n < 8*q n := by
  obtain ⟨T,hT⟩ := h 1 (by norm_num)
  obtain ⟨N,hN⟩ := grows
  refine ⟨max T N, ?_⟩
  intro n hn
  by_contra! hsmall
  obtain ⟨l,g,hg⟩ := fixed_stream kt_rules n (q n)
  have hu := hT ((n+2)+(n+2)) (by omega) l g (hg q).1
  have hl := (hg q).2 le_rfl
  have hgrowth := hN n (q n) (by omega) hsmall
  have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (diag_growth kt_rules n)
    (show (0:ℝ) ≤ (1/2)^(q n) * (1/2)^(q n) by positivity))
    (show (0:ℝ) ≤ 1024*((n:ℝ)+2)^3 by positivity)
  push_cast at hl hu
  linarith only [hgrowth,hm,hl,hu]

/-- The counterexample uses one fixed mixing matrix for all schedules.
The asymptotic statements refer to worst-case regret at the origin. -/
theorem resolution : CommunicationQuestion := by
  refine ⟨matrix_ok, finite_bound, fun q h => ⟨necessary q h,
    total_growth q (necessary q h)⟩, ?_⟩
  rintro ⟨q,⟨B,hB⟩,h⟩
  obtain ⟨N,hN⟩ := necessary q h
  have e := hN (N+8*B) (by omega)
  have b := hB (N+8*B)
  omega

#print axioms resolution

end Split
