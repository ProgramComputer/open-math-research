import Polynomial

/-! Verify both Fréchet derivatives using the remainders in the independent target. -/
noncomputable section
namespace CubicStep

def sizeSq (B : Sym) : ℝ := normSq (B.1, B.2.1) + normSq (B.2.1, B.2.2)

theorem action_bound (B : Sym) (h : Vec) : normSq (act B h) ≤ sizeSq B * normSq h := by
  unfold sizeSq
  rw [add_mul]
  exact add_le_add (cauchy (B.1, B.2.1) h) (cauchy (B.2.1, B.2.2) h)

private theorem near (x h : Vec) (hh : normSq h ≤ 1) :
    (F (x+h) - F x - dot (G x) h) ^ 2 ≤
      (sizeSq (H x) + 1) * normSq h * normSq h := by
  rw [linearError]
  have hn := nonneg h
  have q := cauchy h (act (A h) h)
  rw [similarity] at q
  have p := (cauchy h (act (H x) h)).trans (mul_le_mul_of_nonneg_left
    (action_bound (H x) h) hn)
  have c := mul_le_mul_of_nonneg_left hh (sq_nonneg (normSq h))
  have sum (u v : ℝ) : (u / 2 + v / 6) ^ 2 ≤ u ^ 2 + v ^ 2 := by
    nlinarith only [sq_nonneg u, sq_nonneg v, sq_nonneg (u - v)]
  refine (sum _ _).trans ?_
  linarith only [p, q, c]

theorem first : IsGradient F G := by
  intro x ε he
  have hp : 0 < sizeSq (H x) + 1 := add_pos_of_nonneg_of_pos
    (add_nonneg (nonneg _) (nonneg _)) zero_lt_one
  let δ := min 1 (ε ^ 2 / (sizeSq (H x) + 1))
  have hd : 0 < δ := lt_min zero_lt_one (div_pos (pow_pos he _) hp)
  refine ⟨δ, hd, ?_⟩
  intro h hh
  have hd1 : δ ≤ 1 := min_le_left _ _
  have hr : normSq h ≤ δ :=
    hh.le.trans (by nlinarith only [mul_le_mul_of_nonneg_left hd1 hd.le])
  refine (near x h (hr.trans hd1)).trans (mul_le_mul_of_nonneg_right ?_ (nonneg h))
  rw [mul_comm]
  exact (le_div_iff₀ hp).mp (hr.trans (min_le_right _ _))

theorem second : IsHessian G H := by
  intro x ε he
  refine ⟨ε, he, ?_⟩
  intro h hh
  rw [gradientError]
  nlinarith only [sq_nonneg (normSq h), mul_le_mul_of_nonneg_right hh.le (nonneg h)]

end CubicStep
end
