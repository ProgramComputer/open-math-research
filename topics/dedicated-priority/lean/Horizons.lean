import Scaling

noncomputable section
namespace Dedicated

theorem ceiling (π : Rule) (w : State → ℕ)
    (h : ∀ x, num x (π x) w ≤ 111003 * w x) (n : ℕ) (x : State) :
    horizon π n x ≤ scale w x := by
  induction n generalizing x with
  | zero =>
    unfold scale
    exact div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)
  | succ n ih =>
    exact (mon x (π x) ih).trans (bounded (h x))

theorem bounded_totals (π : Rule) (x : State) : BddAbove (totals π x) := by
  refine ⟨scale cap x, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact ceiling π cap (fun y => coarse y (π y)) n x

theorem up_value (x : State) : value witness x ≤ scale hi x := by
  refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨n, rfl⟩
  exact ceiling witness hi high n x

/-- A uniform error tending to zero. Using a rational upper bound on
the discount keeps the geometric error estimate independent of the state. -/
def err (n : ℕ) : ℝ := 24 * (15/16 : ℝ) ^ n

theorem contraction (n : ℕ) : 101003 / 111003 * err n ≤ err (n+1) := by
  have hn : 0 ≤ err n := mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  rw [show err (n+1) = 15 / 16 * err n by unfold err; rw [pow_succ]; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) hn


theorem iterate (π : Rule) (hp : feasible π) (n : ℕ) (x : State) :
    scale lo x - err n ≤ horizon π n x := by
  induction n generalizing x with
  | zero =>
    have hx : (lo x : ℝ) ≤ 14000 := by exact_mod_cast lo_le x
    rw [horizon]
    unfold err scale
    rw [pow_zero]
    linarith
  | succ n ih =>
    have hs : scale lo x ≤ step x (π x) (scale lo) := by
      rw [scaled, scale]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast low x (π x) (hp x)
    have h := mon x (π x) (f := fun y => scale lo y - err n) ih
    rw [shift] at h
    rw [horizon]
    exact (sub_le_sub hs (contraction n)).trans h

end Dedicated
end
